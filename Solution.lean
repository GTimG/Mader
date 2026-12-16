module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Proof of the two Mader bounds

A separation gives a recursive estimate on pairs of vertices. The formal
argument proves a deterministic dual of the manuscript's moment estimate
and represents the auxiliary vectors by a positive semidefinite kernel.
Only the two public theorems at the end form the interface of this module.
-/

section SplitSection

open SimpleGraph Finset

namespace Mader

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- Absence of an induced subgraph surviving the deletion of up to k vertices. -/
def Bad (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ ∃ U : Finset V, k + 2 ≤ U.card ∧
    ∀ T : Finset V, T ⊆ U → T.card ≤ k → (G.induce (↑(U \ T) : Set V)).Connected

structure Cut (G : SimpleGraph V) (k : ℕ) (U A B S : Finset V) : Prop where
  parts : U = A ∪ B ∪ S
  ab : Disjoint A B
  sep : Disjoint (A ∪ B) S
  size : S.card = k
  left : A.Nonempty
  right : B.Nonempty
  gap : ∀ i ∈ A, ∀ j ∈ B, ¬ G.Adj i j

variable {U A B S : Finset V}

lemma Cut.as (h : Cut G k U A B S) : Disjoint A S :=
  disjoint_union_left.mp h.sep |>.1

lemma Cut.bs (h : Cut G k U A B S) : Disjoint B S :=
  disjoint_union_left.mp h.sep |>.2

lemma Cut.card (h : Cut G k U A B S) : U.card = A.card + B.card + k := by
  rw [h.parts, card_union_of_disjoint h.sep, card_union_of_disjoint h.ab, h.size]

/-- Enlarge the deleted set to size k, reserving two disconnected vertices. -/
theorem Bad.cut (bad : Bad G k) (hU : k + 2 ≤ U.card) : ∃ A B S, Cut G k U A B S := by
  classical
  obtain ⟨T, hT, hc, hdisc⟩ : ∃ T : Finset V, T ⊆ U ∧ T.card ≤ k ∧
      ¬ (G.induce (↑(U \ T) : Set V)).Connected := by
    by_contra! all
    exact bad ⟨U, hU, all⟩
  let R := U \ T
  let H := G.induce (↑R : Set V)
  have hr : R.card = U.card - T.card := card_sdiff_of_subset hT
  have hn : Nonempty (↥R) := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < R.card by omega)
    exact ⟨⟨v, hv⟩⟩
  have hfail : ¬ H.Preconnected := fun h => hdisc (H.connected_iff.mpr ⟨h, hn⟩)
  unfold SimpleGraph.Preconnected at hfail
  push Not at hfail
  obtain ⟨x, y, hxy⟩ := hfail
  obtain ⟨L, hxyL, hLR, hL⟩ := exists_subsuperset_card_eq
    (show ({x.val, y.val} : Finset V) ⊆ R from
      insert_subset x.property (singleton_subset_iff.mpr y.property))
    (show ({x.val, y.val} : Finset V).card ≤ U.card - k from
      (card_insert_le _ _).trans (by rw [card_singleton]; omega)) (by omega)
  have hLU : L ⊆ U := hLR.trans sdiff_subset
  -- Restrict a component of H to L, retaining x and excluding y.
  let P := fun v : V => ∃ hv : v ∈ R, H.Reachable x ⟨v, hv⟩
  let A := L.filter P
  let B := L.filter (fun v => ¬ P v)
  have hu : A ∪ B = L := filter_union_filter_not_eq P L
  refine ⟨A, B, U \ L, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu, union_sdiff_of_subset hLU]
  · exact disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2
  · rw [hu]; exact disjoint_sdiff
  · rw [card_sdiff_of_subset hLU, hL]; omega
  · exact ⟨x.val, mem_filter.mpr ⟨hxyL (by simp), x.property, Reachable.rfl⟩⟩
  · refine ⟨y.val, mem_filter.mpr ⟨hxyL (by simp), ?_⟩⟩
    rintro ⟨_, hy⟩
    exact hxy hy
  · intro i hi j hj hij
    obtain ⟨_, hiR, path⟩ := mem_filter.mp hi
    obtain ⟨hjL, outside⟩ := mem_filter.mp hj
    have step : H.Adj ⟨i, hiR⟩ ⟨j, hLR hjL⟩ := hij
    exact outside ⟨hLR hjL, path.trans step.reachable⟩

end Mader

end SplitSection

section PairsSection

/-! Ordered pairs, including the diagonal. The two arguments of a kernel need
not be symmetric. In particular the cross term always includes both directions. -/

open Finset SimpleGraph
namespace Mader
variable {V : Type*}

abbrev Kernel (V : Type*) := V → V → ℝ

def rect (A B : Finset V) (F : Kernel V) := ∑ i ∈ A, ∑ j ∈ B, F i j
def total (A : Finset V) (F : Kernel V) := rect A A F
def cross (A B : Finset V) (F : Kernel V) := rect A B F + rect B A F
def scale (x : V → ℝ) (F : Kernel V) : Kernel V := fun i j => x i * x j * F i j

variable {A B S U : Finset V} {F H : Kernel V}

lemma rect_le (h : ∀ i ∈ A, ∀ j ∈ B, F i j ≤ H i j) : rect A B F ≤ rect A B H :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj

lemma rect_eq (h : ∀ i ∈ A, ∀ j ∈ B, F i j = H i j) : rect A B F = rect A B H :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i hi j hj

lemma total_le (h : ∀ i ∈ A, ∀ j ∈ A, F i j ≤ H i j) : total A F ≤ total A H :=
  rect_le h

lemma total_eq (h : ∀ i ∈ A, ∀ j ∈ A, F i j = H i j) : total A F = total A H :=
  rect_eq h

lemma rect_linear (A B : Finset V) (F : Kernel V) (p q : ℝ) :
    rect A B (fun i j => p * F i j + q) = p * rect A B F + A.card * (B.card : ℝ) * q := by
  simp [rect, sum_add_distrib, ← mul_sum]; ring

lemma rect_affine (p q : ℝ) (h : ∀ i ∈ A, ∀ j ∈ B, F i j = p * H i j + q) :
    rect A B F = p * rect A B H + A.card * (B.card : ℝ) * q :=
  (rect_eq (H := fun i j => p * H i j + q) h).trans (rect_linear A B H p q)

lemma rect_mul (p : ℝ) (h : ∀ i ∈ A, ∀ j ∈ B, F i j = p * H i j) :
    rect A B F = p * rect A B H := by
  simpa using rect_affine (A := A) (B := B) (F := F) (H := H) p 0
    (fun i hi j hj => by rw [h i hi j hj, add_zero])

lemma rect_const (A B : Finset V) (p : ℝ) :
    rect A B (fun _ _ => p) = A.card * (B.card : ℝ) * p := by
  simp [rect, mul_assoc]

lemma total_sub (A : Finset V) (F H : Kernel V) :
    total A (fun i j => F i j - H i j) = total A F - total A H := by
  simp [total, rect, sum_sub_distrib]

lemma scale_one (A : Finset V) (x : V → ℝ) :
    total A (fun i j => x i * x j) = (∑ i ∈ A, x i)^2 := by
  rw [sq, sum_mul_sum]; rfl

variable [DecidableEq V]

lemma rect_union_left (h : Disjoint A B) (S : Finset V) (F : Kernel V) :
    rect (A ∪ B) S F = rect A S F + rect B S F := sum_union h

lemma rect_union_right (h : Disjoint A B) (S : Finset V) (F : Kernel V) :
    rect S (A ∪ B) F = rect S A F + rect S B F := by
  simp only [rect, sum_union h, sum_add_distrib]

lemma total_union (h : Disjoint A B) (F : Kernel V) :
    total (A ∪ B) F = total A F + cross A B F + total B F := by
  unfold total cross
  rw [rect_union_left h, rect_union_right h, rect_union_right h]; ring

lemma cross_union (h : Disjoint A B) (S : Finset V) (F : Kernel V) :
    cross (A ∪ B) S F = cross A S F + cross B S F := by
  unfold cross
  rw [rect_union_left h, rect_union_right h]; ring

def mark (S : Finset V) (t : ℝ) (i : V) := if i ∈ S then t else 1

lemma total_scale (h : Disjoint A B) (F : Kernel V) (x : V → ℝ) (a b : ℝ)
    (ha : ∀ i ∈ A, x i = a) (hb : ∀ i ∈ B, x i = b) :
    total (A ∪ B) (scale x F) =
    a^2 * total A F + (a*b) * cross A B F + b^2 * total B F := by
  rw [total_union h]
  unfold total cross
  rw [rect_mul (F := scale x F) (H := F) (a^2) (fun i hi j hj => by rw [scale,ha i hi,ha j hj,sq]),
      rect_mul (F := scale x F) (H := F) (a*b) (fun i hi j hj => by rw [scale,ha i hi,hb j hj]),
      rect_mul (F := scale x F) (H := F) (a*b)
        (fun i hi j hj => by rw [scale,hb i hi,ha j hj,mul_comm b a]),
      rect_mul (F := scale x F) (H := F) (b^2) (fun i hi j hj => by rw [scale,hb i hi,hb j hj,sq])]
  ring

def quad (A S : Finset V) (t : ℝ) (F : Kernel V) :=
  total A F + t * cross A S F + t^2 * total S F

lemma mark_off (h : Disjoint A S) {i : V} (hi : i ∈ A) (t : ℝ) :
    mark S t i = 1 := ite_eq_right (Finset.disjoint_left.mp h hi)

lemma mark_on {i : V} (hi : i ∈ S) (t : ℝ) : mark S t i = t := ite_eq_left hi

lemma quad_eq (h : Disjoint A S) (t : ℝ) (F : Kernel V) :
    total (A ∪ S) (scale (mark S t) F) = quad A S t F := by
  rw [total_scale h F _ 1 t (fun _ hi => mark_off h hi t) (fun _ hi => mark_on hi t)]
  simp [quad]

def GoodPair (G : SimpleGraph V) (i j : V) := i = j ∨ G.Adj i j

variable {G : SimpleGraph V} {k : ℕ}

lemma Cut.flip (h : Cut G k U A B S) : Cut G k U B A S where
  parts := by rw [h.parts, union_comm A B]
  ab := h.ab.symm
  sep := by rw [union_comm]; exact h.sep
  size := h.size
  left := h.right
  right := h.left
  gap := fun _ hi _ hj e => h.gap _ hj _ hi e.symm

lemma Cut.missing (h : Cut G k U A B S) {i j} (hi : i ∈ A) (hj : j ∈ B) :
    ¬GoodPair G i j := by
  rintro (rfl | e)
  · exact Finset.disjoint_left.mp h.ab hi hj
  · exact h.gap _ hi _ hj e

lemma Cut.count (h : Cut G k U A B S) (hz : ∀ i j, ¬GoodPair G i j → F i j = 0) :
    total U F = total A F + cross A S F + total B F + cross B S F + total S F := by
  have e : cross A B F = 0 := by
    unfold cross
    rw [rect_eq (H := fun _ _ => 0) (fun i hi j hj => hz i j (h.missing hi hj)),
        rect_eq (H := fun _ _ => 0) (fun i hi j hj => hz i j (h.flip.missing hi hj))]
    simp [rect]
  rw [h.parts, total_union h.sep, total_union h.ab, cross_union h.ab, e]
  ring

lemma Cut.count_le (h : Cut G k U A B S) (hz : ∀ i j, ¬GoodPair G i j → F i j ≤ 0) :
    total U F ≤ total A F + cross A S F + total B F + cross B S F + total S F := by
  have e : cross A B F ≤ 0 := by
    have a := rect_le (A := A) (B := B) (F := F) (H := fun _ _ => 0)
      (fun i hi j hj => hz i j (h.missing hi hj))
    have b := rect_le (A := B) (B := A) (F := F) (H := fun _ _ => 0)
      (fun i hi j hj => hz i j (h.flip.missing hi hj))
    simpa [cross, rect_const] using add_le_add a b
  rw [h.parts, total_union h.sep, total_union h.ab, cross_union h.ab]
  linarith

end Mader

end PairsSection

section ReciprocalSection

/-! Dual form of the random-weights argument. Rather than construct a finite
distribution, propagate a lower bound d on λ xᵢ xⱼ Fᵢⱼ + r/λ for every λ ≥ 1.
The two children use λ/p on internal pairs, λ on the overlap and λ on
crossing pairs. Conditional negativity gives the required Jensen step. -/

open SimpleGraph Finset
namespace Mader

variable {V : Type*} {F d : Kernel V} {x : V → ℝ} {G : SimpleGraph V}
  {U A B S : Finset V} {k : ℕ} {r p q : ℝ}

def PSD (J : Kernel V) : Prop := ∀ (T : Finset V) (z : V → ℝ), 0 ≤ total T (scale z J)

def CND (F : Kernel V) : Prop :=
  ∀ (T : Finset V) (z : V → ℝ), (∑ i ∈ T, z i) = 0 → total T (scale z F) ≤ 0

structure Demand (G : SimpleGraph V) (F : Kernel V) (r : ℝ) (x : V → ℝ) (d : Kernel V) :
    Prop where
  miss : ∀ i j, ¬ GoodPair G i j → d i j ≤ 0
  price : ∀ i j, GoodPair G i j → ∀ l : ℝ, 1 ≤ l →
    d i j ≤ l * scale x F i j + r/l

lemma Demand.base (h : Demand G F r x d) (hr : 0 ≤ r)
    (hx : ∀ i, 0 < x i) (hf : ∀ i j, 0 ≤ F i j) (U : Finset V) :
    total U d ≤ total U (scale x F) + r * (U.card : ℝ)^2 := by
  have e : total U d ≤ rect U U (fun i j => 1 * scale x F i j + r) := by
    apply rect_le
    intro i _ j _
    by_cases hij : GoodPair G i j
    · simpa using h.price i j hij 1 le_rfl
    · exact (h.miss i j hij).trans (by
        have := hf i j
        have := hx i
        have := hx j
        unfold scale
        positivity)
  rw [rect_linear] at e
  unfold total at *
  linarith

variable [DecidableEq V]

/-- On the chosen exterior, increase the mass by the reciprocal probability. -/
noncomputable def branch (A : Finset V) (p : ℝ) (x : V → ℝ) (i : V) :=
  (if i ∈ A then 1/p else 1) * x i

noncomputable def bill (A : Finset V) (p r : ℝ) (d : Kernel V) : Kernel V := fun i j =>
  if i ∈ A then
    if j ∈ A then d i j / p else (d i j - (1-p)*r) / p
  else if j ∈ A then (d i j - (1-p)*r) / p else d i j

lemma Demand.child (h : Demand G F r x d) (hr : 0 ≤ r) (hp : 0 < p) (hp' : p ≤ 1)
    (A : Finset V) : Demand G F r (branch A p x) (bill A p r d) := by
  constructor
  · intro i j hij
    have e := h.miss i j hij
    have ne : d i j - (1-p)*r ≤ 0 :=
      sub_nonpos.mpr (e.trans (mul_nonneg (by linarith) hr))
    unfold bill
    split_ifs
    · exact div_nonpos_of_nonpos_of_nonneg e hp.le
    · exact div_nonpos_of_nonpos_of_nonneg ne hp.le
    · exact div_nonpos_of_nonpos_of_nonneg ne hp.le
    · exact e
  · intro i j hij l hl
    have hl' : 0 < l := by linarith
    have h₁ := h.price i j hij l hl
    have h₂ := h.price i j hij (l/p) ((le_div_iff₀ hp).mpr (by linarith))
    have h₃ : r/l ≤ r := (div_le_iff₀ hl').mpr (by nlinarith)
    have h₄ : d i j - (1-p)*r ≤ l * scale x F i j + p*(r/l) := by
      linarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h₃)]
    unfold scale at *
    unfold bill branch
    split_ifs
    · apply (div_le_iff₀ hp).mpr
      convert h₂ using 1
      field_simp
    · apply (div_le_iff₀ hp).mpr
      convert h₄ using 1
      field_simp
    · apply (div_le_iff₀ hp).mpr
      convert h₄ using 1
      field_simp
    · simpa using h₁

lemma bill_total (h : Disjoint A S) (hp : 0 < p) (r : ℝ) (d : Kernel V) :
    p * total (A ∪ S) (bill A p r d) =
    total A d + cross A S d + p * total S d - 2 * A.card * S.card * ((1-p)*r) := by
  have hn := Finset.disjoint_right.mp h
  rw [total_union h]
  unfold total cross
  rw [rect_mul (A := A) (B := A) (H := d) (1/p)
        (fun i hi j hj => by simp [bill, hi, hj, div_eq_mul_inv, mul_comm]),
      rect_affine (A := A) (B := S) (H := d) (1/p) (-(1-p)*r/p)
        (fun i hi j hj => by simp only [bill, hi, hn hj, ↓reduceIte]; ring),
      rect_affine (A := S) (B := A) (H := d) (1/p) (-(1-p)*r/p)
        (fun i hi j hj => by simp only [bill, hn hi, hj, ↓reduceIte]; ring),
      rect_eq (A := S) (B := S) (H := d)
        (fun i hi j hj => by simp [bill, hn hi, hn hj])]
  field_simp
  ring

lemma branch_total (h : Disjoint A S) (p : ℝ) (x : V → ℝ) (F : Kernel V) :
    total (A ∪ S) (scale (branch A p x) F) =
    (1/p)^2 * total A (scale x F) + (1/p) * cross A S (scale x F) + total S (scale x F) := by
  have e : scale (branch A p x) F =
      scale (fun i => if i ∈ A then 1/p else 1) (scale x F) := by
    funext i j
    unfold scale branch
    ring
  rw [e, total_scale h _ _ (1/p) 1 (fun _ hi => ite_eq_left hi)
      (fun _ hj => ite_eq_right (Finset.disjoint_right.mp h hj))]
  simp

lemma CND.split (hn : CND F) (h : Cut G k U A B S) (hp : 0 < p) (hq : 0 < q)
    (hs : p + q = 1) (bal : q * (∑ i ∈ A, x i) = p * (∑ i ∈ B, x i)) :
    p * total (A ∪ S) (scale (branch A p x) F) +
    q * total (B ∪ S) (scale (branch B q x) F) ≤ total U (scale x F) := by
  let z := fun i => if i ∈ A then q else -p
  have za : ∀ i ∈ A, z i = q := fun _ hi => ite_eq_left hi
  have zb : ∀ i ∈ B, z i = -p := fun _ hi => ite_eq_right (Finset.disjoint_right.mp h.ab hi)
  have hz : (∑ i ∈ A ∪ B, z i * x i) = 0 := by
    rw [sum_union h.ab, sum_congr rfl (fun i hi => congrArg (· * x i) (za i hi)),
      sum_congr (s₁ := B) rfl (fun i hi => congrArg (· * x i) (zb i hi)),
      ← mul_sum, ← mul_sum, bal, neg_mul, add_neg_cancel]
  have he := hn (A ∪ B) (fun i => z i * x i) hz
  have e : scale (fun i => z i * x i) F = scale z (scale x F) := by
    funext i j
    unfold scale
    ring
  rw [e, total_scale h.ab _ _ q (-p) za zb] at he
  rw [branch_total h.as, branch_total h.bs, h.parts, total_union h.sep, total_union h.ab,
    cross_union h.ab]
  have hpq : 1/p - 1 = q/p := by field_simp; linarith
  have hqp : 1/q - 1 = p/q := by field_simp; linarith
  have e' : q/p * total A (scale x F) + p/q * total B (scale x F) ≤ cross A B (scale x F) := by
    field_simp
    linarith
  rw [mul_add p, mul_add p, mul_add q, mul_add q, ← mul_assoc p, ← mul_assoc q,
    show p*(1/p)^2 = 1/p by field_simp, show q*(1/q)^2 = 1/q by field_simp,
    ← mul_assoc p, ← mul_assoc q, mul_one_div_cancel hp.ne', mul_one_div_cancel hq.ne']
  rw [← hpq, ← hqp] at e'
  linarith only [e', congrArg (· * total S (scale x F)) hs]

lemma branch_pos (A : Finset V) (hp : 0 < p) (hx : ∀ i, 0 < x i) :
    ∀ i, 0 < branch A p x i := by
  intro i
  have := hx i
  unfold branch
  split <;> positivity

lemma reciprocal (bad : Bad G k) (hn : CND F) (hf : ∀ i j, 0 ≤ F i j)
    (hr : 0 ≤ r) (hx : ∀ i, 0 < x i) (hd : Demand G F r x d)
    (g : ℕ) (hg : 0 < g) (hu : U.card = k + g) :
    total U d ≤ total U (scale x F) + r * ((k:ℝ)^2 + 2*k*g + 1) := by
  classical
  induction g using Nat.strong_induction_on generalizing U x d with
  | ind g ih =>
    by_cases h1 : g = 1
    · have h := hd.base hr hx hf U
      rw [hu, h1, Nat.cast_add, Nat.cast_one] at h
      rw [h1, Nat.cast_one]
      linarith
    obtain ⟨A,B,S,H⟩ := bad.cut (show k + 2 ≤ U.card by omega)
    have ha := card_pos.mpr H.left
    have hb := card_pos.mpr H.right
    have hg' : g = A.card + B.card := by have := H.card; omega
    have pa := sum_pos (s := A) (fun i _ => hx i) H.left
    have pb := sum_pos (s := B) (fun i _ => hx i) H.right
    let a := ∑ i ∈ A, x i
    let b := ∑ i ∈ B, x i
    change 0 < a at pa
    change 0 < b at pb
    let p := a/(a+b)
    let q := b/(a+b)
    have hp : 0 < p := by unfold p; positivity
    have hq : 0 < q := by unfold q; positivity
    have hs : p+q = 1 := by unfold p q; rw [← add_div, div_self (by positivity)]
    have hb' : q * a = p * b := by unfold p q; ring
    have hc := hn.split (x := x) H hp hq hs hb'
    have la := mul_le_mul_of_nonneg_left
      (ih A.card (by omega) (branch_pos A hp hx) (hd.child hr hp (by linarith) A) ha
        (show (A ∪ S).card = k + A.card by rw [card_union_of_disjoint H.as,H.size,add_comm]))
      hp.le
    have lb := mul_le_mul_of_nonneg_left
      (ih B.card (by omega) (branch_pos B hq hx) (hd.child hr hq (by linarith) B) hb
        (show (B ∪ S).card = k + B.card by rw [card_union_of_disjoint H.bs,H.size,add_comm]))
      hq.le
    rw [bill_total H.as hp, H.size] at la
    rw [bill_total H.bs hq, H.size] at lb
    rw [hg', Nat.cast_add]
    apply (H.count_le hd.miss).trans
    have extra := congrArg (· * (total S d - r * ((k:ℝ)^2+1))) hs
    linarith only [la, lb, hc, extra]

end Mader

end ReciprocalSection

section LocalSection

/-! Local estimate (Lemma 3). We use Gram kernels rather than choosing a
dimension for the vectors. The cross correction itself is a squared distance. -/

open SimpleGraph Finset
namespace Mader

noncomputable section
variable {V : Type*} {J : Kernel V} {G : SimpleGraph V} {k : ℕ} {A B U S : Finset V}
  {r s u t l w : ℝ}

structure Gram (J : Kernel V) : Prop where
  psd : PSD J
  lo : ∀ i j, 0 ≤ J i j
  hi : ∀ i j, J i j ≤ 1

lemma inner_bound (hu : 0 < u) (hr : u * r = 1) (hl : 1 ≤ l) (c w : ℝ) :
    2*c*w ≤ l * (c*c * (u * w^2)) + r/l := by
  have lp : 0 < l := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos hu lp)
  rw [mul_add, show u*l*(r/l) = 1 by rw [← hr]; field_simp]
  nlinarith only [sq_nonneg (u*l*c*w-1)]

lemma cross_bound (hr : 0 < r) (hr' : r ≤ 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hl : 1 ≤ l) (hw' : w ≤ 1) :
    2*w ≤ s*l*w^2 + r/l + (2-s-r) + max (r-s) 0 * (l-1) := by
  have lp : 0 < l := by linarith
  have hm := le_max_left (r-s) (0:ℝ)
  have hz := le_max_right (r-s) (0:ℝ)
  by_cases h : s*l ≤ 1
  · have hrl : r/l ≤ r := (div_le_iff₀ lp).mpr (by nlinarith)
    have h₁ := mul_nonneg (show 0 ≤ max (r-s) 0 + s - r/l by linarith) (sub_nonneg.mpr hl)
    have h₂ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw')
    have h₃ := mul_nonneg (mul_pos hs lp).le (sq_nonneg (1-w))
    linarith only [h₁,h₂,h₃,div_mul_cancel₀ r lp.ne']
  · have hp := mul_pos hs lp
    have h₁ : 2*w - s*l*w^2 ≤ 1/(s*l) := by
      rw [le_div_iff₀ hp]
      nlinarith only [sq_nonneg (s*l*w-1)]
    have h₂ : 1/(s*l) - r/l ≤ 1-s*r := by
      have hsr : 0 ≤ 1-s*r := by nlinarith
      have hsl : 1 ≤ s*l := by linarith
      rw [show 1/(s*l) - r/l = (1-s*r)/(s*l) by field_simp]
      exact (div_le_iff₀ hp).mpr (by nlinarith)
    linarith [mul_nonneg hz (sub_nonneg.mpr hl), mul_nonneg (sub_nonneg.mpr hs')
      (sub_nonneg.mpr hr')]

def weight (J : Kernel V) (i j : V) := Real.sqrt (1-J i j)

lemma Gram.w2 (hj : Gram J) (i j : V) : weight J i j ^ 2 = 1-J i j :=
  Real.sq_sqrt (sub_nonneg.mpr (hj.hi i j))

lemma Gram.w1 (hj : Gram J) (i j : V) : weight J i j ≤ 1 := by
  simpa only [weight, Real.sqrt_one] using
    Real.sqrt_le_sqrt (show 1-J i j ≤ 1 by linarith [hj.lo i j])

lemma total_linear (T : Finset V) (F H : Kernel V) (a b : ℝ) :
    total T (fun i j => a * F i j + b * H i j) = a * total T F + b * total T H := by
  simp only [total, rect, sum_add_distrib, mul_sum]

lemma dist_sum (T : Finset V) (z y : V → ℝ) (hz : ∑ i ∈ T, z i = 0) :
    total T (scale z (fun i j => (y i - y j)^2)) = -2 * (∑ i ∈ T, z i * y i)^2 := by
  calc
    _ = total T (fun i j => (z i * y i^2) * z j + z i * (z j * y j^2)
           - 2 * ((z i*y i)*(z j*y j))) := by
      apply total_eq
      intros
      unfold scale
      ring
    _ = _ := by
      simp only [total, rect, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hz]
      ring

variable [DecidableEq V]

def flag (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0
def bridge (S : Finset V) : Kernel V := fun i j => (flag S i - flag S j)^2
def cost (J : Kernel V) (S : Finset V) (u a : ℝ) : Kernel V :=
  fun i j => u * (1-J i j) + a * bridge S i j

lemma Gram.cost_cnd (hj : Gram J) (S : Finset V) {a : ℝ} (hu : 0 < u) (ha : 0 ≤ a) :
    CND (cost J S u a) := by
  intro T z hz
  have e : scale z (cost J S u a) = fun i j =>
      u * (z i*z j - scale z J i j) + a * scale z (bridge S) i j := by
    funext i j
    unfold scale cost
    ring
  rw [e, total_linear T (fun i j => z i*z j - scale z J i j) (scale z (bridge S)),
    total_sub T (fun i j => z i * z j) (scale z J), scale_one, hz]
  unfold bridge
  rw [dist_sum T z _ hz]
  have h := hj.psd T z
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos ha (by nlinarith [sq_nonneg (∑ i ∈ T, z i * flag S i)]))

instance goodDec (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    Decidable (GoodPair G i j) := by unfold GoodPair; infer_instance

def score (G : SimpleGraph V) [DecidableRel G.Adj] (J : Kernel V) : Kernel V :=
  fun i j => if GoodPair G i j then weight J i j else 0

variable [DecidableRel G.Adj]

lemma score_zero (G : SimpleGraph V) [DecidableRel G.Adj] (J : Kernel V) (i j : V)
    (h : ¬GoodPair G i j) : score G J i j = 0 := by simp [score,h]

def discount (S : Finset V) (t : ℝ) (F : Kernel V) : Kernel V :=
  fun i j => if i ∈ S ∧ j ∈ S then t * F i j else F i j

def localBill (G : SimpleGraph V) [DecidableRel G.Adj] (J : Kernel V)
    (S : Finset V) (t c : ℝ) : Kernel V :=
  fun i j => 2 * discount S t (score G J) i j + (-c) * bridge S i j

lemma local_demand (hj : Gram J) (S : Finset V) (ht : 0 < t) (hu : 0 < u)
    (hr : 0 < r) (hr' : r ≤ 1) (he : u * r = 1) (hs' : u * t ≤ 1) :
    Demand G (cost J S u (max (r-u*t) 0 / t)) r (mark S t)
      (localBill G J S t (2-u*t-r-max (r-u*t) 0)) := by
  have hs := mul_pos hu ht
  constructor
  · intro i j hij
    have hc : max (r-u*t) 0 ≤ 2-u*t-r := max_le (by linarith) (by linarith)
    simp only [localBill, discount, score_zero G J i j hij, mul_zero, ite_self, zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · intro i j hij l hl
    have e := cross_bound (w := weight J i j) hr hr' hs hs' hl (hj.w1 i j)
    change 2 * weight J i j ≤ _ at e
    have en := inner_bound hu he hl 1 (weight J i j)
    have et := inner_bound hu he hl t (weight J i j)
    have he' := div_mul_cancel₀ (max (r-u*t) 0) ht.ne'
    simp only [localBill, discount, score, hij, ↓reduceIte, scale, cost, bridge, flag, mark,
      ← hj.w2 i j]
    by_cases hi : i ∈ S <;> by_cases hh : j ∈ S <;>
      simp only [hi,hh,not_false_eq_true,↓reduceIte,and_self,and_false,false_and,
        sub_self, zero_pow, Ne, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, add_zero,
        sub_zero, zero_sub, neg_sq, one_pow, mul_one, one_mul]
    · linarith only [et]
    · linarith only [e, congrArg (l * ·) he']
    · linarith only [e, congrArg (l * ·) he']
    · linarith only [en]

lemma sum_mark (h : Disjoint A S) (t : ℝ) :
    ∑ i ∈ A ∪ S, mark S t i = A.card + t * (S.card : ℝ) := by
  rw [sum_union h, sum_congr (s₁ := A) rfl (fun i hi => mark_off h hi t),
    sum_congr (s₁ := S) rfl (fun i hi => mark_on hi t)]
  simp [mul_comm]

lemma sum_bridge (h : Disjoint A S) :
    total (A ∪ S) (bridge S) = 2 * A.card * (S.card : ℝ) := by
  have h₀ : ∀ i ∈ A, flag S i = 0 := fun _ hi => ite_eq_right (Finset.disjoint_left.mp h hi)
  have h₁ : ∀ i ∈ S, flag S i = 1 := fun _ hi => ite_eq_left hi
  rw [total_union h]
  unfold total cross
  rw [rect_eq (A := A) (B := A) (H := fun _ _ => 0)
        (fun i hi j hj => by simp [bridge,h₀ i hi,h₀ j hj]),
      rect_eq (A := A) (B := S) (H := fun _ _ => 1)
        (fun i hi j hj => by simp [bridge,h₀ i hi,h₁ j hj]),
      rect_eq (A := S) (B := A) (H := fun _ _ => 1)
        (fun i hi j hj => by simp [bridge,h₁ i hi,h₀ j hj]),
      rect_eq (A := S) (B := S) (H := fun _ _ => 0)
        (fun i hi j hj => by simp [bridge,h₁ i hi,h₁ j hj])]
  simp only [rect_const]
  ring

lemma cost_total (h : Disjoint A S) (u t a : ℝ) (J : Kernel V) :
    total (A ∪ S) (scale (mark S t) (cost J S u a)) =
      u * ((A.card + t * (S.card : ℝ))^2 - quad A S t J) + (a*t)*(2*A.card*S.card) := by
  let x := mark S t
  have e : scale x (cost J S u a) =
      fun i j => u * (x i*x j - scale x J i j) + (a*t)*bridge S i j := by
    funext i j
    unfold scale cost x bridge flag mark
    split_ifs <;> ring
  rw [e, total_linear (A ∪ S) (fun i j => x i*x j - scale x J i j) (bridge S),
      total_sub (A ∪ S) (fun i j => x i*x j) (scale x J), scale_one, sum_bridge h]
  unfold x
  rw [sum_mark h, quad_eq h]

/-- E_t, with the diagonal included even on the discounted set. -/
def E (A S : Finset V) (t : ℝ) (F : Kernel V) :=
  total A F + cross A S F + t * total S F

lemma discount_total (h : Disjoint A S) (t : ℝ) (F : Kernel V) :
    total (A ∪ S) (discount S t F) = E A S t F := by
  rw [total_union h]
  unfold E total cross
  have hn := Finset.disjoint_left.mp h
  rw [rect_eq (A := A) (B := A) (H := F)
        (fun i hi _ _ => by simp [discount,hn hi]),
      rect_eq (A := A) (B := S) (H := F)
        (fun i hi _ _ => by simp [discount,hn hi]),
      rect_eq (A := S) (B := A) (H := F)
        (fun _ _ j hj => by simp [discount,hn hj]),
      rect_mul (A := S) (B := S) (H := F) t
        (fun i hi j hj => by simp [discount,hi,hj])]

lemma local_arith {b K D X Y : ℝ} (hb : 0 < b) (hk : 0 < K)
    (h : 2 * X + (-(2 - K / b * t - b / K - D)) * (2 * b * K) ≤
        K / b * ((b + t * K) ^ 2 - Y) + D * (2 * b * K) + b / K * (K ^ 2 + 2 * K * b + 1)) :
    X ≤ 3 * K * b + K / (2 * b) * (t ^ 2 * K ^ 2 - Y) + b / (2 * K) := by
  field_simp at h ⊢
  linarith only [h]

lemma local_estimate (bad : Bad G k) (hj : Gram J) (h : Disjoint A S)
    (hS : S.card = k) (hb : 0 < A.card) (hb' : A.card ≤ k)
    (ht : 0 < t) (ht' : t ≤ (A.card : ℝ) / k) :
    E A S t (score G J) ≤ 3*(k:ℝ)*A.card +
      k/(2*(A.card:ℝ)) * (t^2*k^2 - quad A S t J) + A.card/(2*(k:ℝ)) := by
  let b := (A.card : ℝ)
  let K := (k : ℝ)
  have bp : 0 < b := by unfold b; exact_mod_cast hb
  have bk : b ≤ K := by unfold b K; exact_mod_cast hb'
  have kp := bp.trans_le bk
  have hu : 0 < K/b := by positivity
  have hs : K/b*t ≤ 1 := by
    change t ≤ b/K at ht'
    rw [div_mul_eq_mul_div, div_le_iff₀ bp, one_mul, mul_comm]
    exact (le_div_iff₀ kp).mp ht'
  let D := max (b/K - K/b*t) 0
  have ha : 0 ≤ D/t := div_nonneg (le_max_right _ _) ht.le
  have hd := local_demand (G := G) hj S ht hu (show 0 < b/K by positivity)
    ((div_le_iff₀ kp).mpr (by simpa using bk)) (by field_simp) hs
  have hn : ∀ i j, 0 ≤ cost J S (K/b) (D/t) i j := fun i j =>
    add_nonneg (mul_nonneg hu.le (sub_nonneg.mpr (hj.hi i j))) (mul_nonneg ha (sq_nonneg _))
  have hx : ∀ i, 0 < mark S t i := by intro i; unfold mark; split <;> positivity
  have hh := reciprocal bad (hj.cost_cnd S hu ha) hn (show 0 ≤ b/K by positivity) hx hd
    A.card hb (show (A ∪ S).card = k + A.card by rw [card_union_of_disjoint h,hS,add_comm])
  unfold localBill at hh
  rw [total_linear _ (discount S t (score G J)) (bridge S), discount_total h, sum_bridge h,
    cost_total h, div_mul_cancel₀ D ht.ne', hS] at hh
  exact local_arith (t := t) (D := D) bp kp hh

end
end Mader

end LocalSection

section GlobalSection

/-! Combine both sides of a separation, then apply the resulting estimate to
a lift of the Gram kernel to allow an arbitrary prescribed set. -/

open SimpleGraph Finset
namespace Mader
noncomputable section

variable {V : Type*} {J : Kernel V} {G : SimpleGraph V} {k : ℕ} {A B U S : Finset V}
  {t : ℝ}

lemma Gram.zero : Gram (fun _ _ : V => 0) where
  lo := by simp
  hi := by simp
  psd := by intro T z; simp [total, rect, scale]

variable [DecidableEq V]

/-- Scale the vectors on S by t and add a common orthogonal coordinate. -/
def liftGram (S : Finset V) (t : ℝ) (J : Kernel V) : Kernel V := fun i j =>
  scale (mark S t) J i j + (1-t^2)*(flag S i*flag S j)

lemma Gram.lift (hj : Gram J) (S : Finset V) (ht : 0 < t) (ht' : t ≤ 1) :
    Gram (liftGram S t J) := by
  have ht2 : 0 ≤ 1-t^2 := by nlinarith
  constructor
  · intro T x
    let z := fun i => x i * mark S t i
    let y := fun i => x i * flag S i
    have e : scale x (liftGram S t J) = fun i j =>
        1 * scale z J i j + (1-t^2)*(y i*y j) := by
      funext i j
      unfold scale liftGram scale z y
      ring
    rw [e, total_linear _ (scale z J) (fun i j => y i*y j), one_mul, scale_one]
    exact add_nonneg (hj.psd _ _) (mul_nonneg ht2 (sq_nonneg _))
  · intro i j
    have := hj.lo i j
    unfold liftGram scale mark flag
    split_ifs <;> positivity
  · intro i j
    have h := hj.hi i j
    have hm := mul_le_mul_of_nonneg_left h ht.le
    have h₂ := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    unfold liftGram scale mark flag
    split_ifs <;> linarith

lemma lift_total (h : Disjoint A S) (t : ℝ) (J : Kernel V) :
    total (A ∪ S) (liftGram S t J) = quad A S t J + (1-t^2) * (S.card : ℝ)^2 := by
  have e : liftGram S t J = fun i j =>
      1 * scale (mark S t) J i j + (1-t^2)*(flag S i * flag S j) := by
    simp [liftGram, funext_iff]
  have hf : (∑ i ∈ A ∪ S, flag S i) = (S.card : ℝ) := by
    rw [sum_union h, sum_congr (s₁ := A) (f := flag S) (g := fun _ => (0:ℝ)) rfl
      (fun i hi => ite_eq_right (Finset.disjoint_left.mp h hi)),
      sum_congr (s₁ := S) (f := flag S) (g := fun _ => (1:ℝ)) rfl (fun i hi => ite_eq_left hi)]
    simp
  rw [e,total_linear _ (scale (mark S t) J) (fun i j => flag S i * flag S j),
    one_mul,quad_eq h, scale_one,hf]

variable [DecidableRel G.Adj]

lemma lift_dominates (h : Disjoint A S) (hj : Gram J) (ht : 0 < t) (ht' : t ≤ 1) :
    E A S t (score G J) ≤ total (A ∪ S) (score G (liftGram S t J)) := by
  rw [← discount_total h]
  apply total_le
  intro i _ j _
  by_cases hij : GoodPair G i j
  · simp only [discount,score,hij,↓reduceIte,weight,liftGram,scale,mark,flag]
    have le := mul_le_mul_of_nonneg_right ht' (hj.lo i j)
    by_cases hi : i ∈ S <;> by_cases hh : j ∈ S <;>
      simp only [hi, hh, and_self, and_false, false_and, ↓reduceIte,
        mul_one, one_mul, mul_zero, add_zero, le_refl]
    · rw [show 1 - (t*t*J i j + (1-t^2)) = t^2 * (1-J i j) by ring,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    · exact Real.sqrt_le_sqrt (by linarith)
    · exact Real.sqrt_le_sqrt (by linarith)
  · simp [discount, score, hij]

omit [DecidableEq V] in
lemma cauchy_cut (hj : Gram J) (h : Disjoint A B) (a b : ℝ) :
    0 ≤ b^2 * total A J + (b * -a) * cross A B J + (-a)^2 * total B J := by
  classical
  let z := fun i => if i ∈ A then b else -a
  have hn := hj.psd (A ∪ B) z
  rw [total_scale h J z b (-a) (fun _ hi => ite_eq_left hi)
    (fun _ hi => ite_eq_right (Finset.disjoint_right.mp h hi))] at hn
  exact hn

lemma combine_arith {a b K g x y z u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < K) (hg : g = a + b)
    (hc : 0 ≤ b ^ 2 * x + (b * -a) * y + (-a) ^ 2 * z) :
    (3*K*a + K/(2*a) * ((a/g)^2*K^2 - (x + (a/g)*u + (a/g)^2*w)) + a/(2*K)) +
    (3*K*b + K/(2*b) * ((b/g)^2*K^2 - (z + (b/g)*v + (b/g)^2*w)) + b/(2*K)) ≤
    3*K*g + K/(2*g) * (K^2 - (x+y+z+(u+v)+w)) + g/(2*K) := by
  have gp : 0 < g := by linarith
  apply sub_nonneg.mp
  let c := b ^ 2 * x + (b * -a) * y + (-a) ^ 2 * z
  have hp : 0 ≤ K/(2*g*a*b) * c := mul_nonneg (by positivity) hc
  convert hp using 1
  unfold c
  rw [hg]
  field_simp
  ring

lemma Cut.combine (H : Cut G k U A B S) (hj : Gram J) (hk : 0 < k)
    {g : ℕ} (hg : g = A.card + B.card)
    (ha : E A S (A.card / (g : ℝ)) (score G J) ≤ 3 * (k : ℝ) * A.card +
      k / (2 * (A.card : ℝ)) * ((A.card / (g : ℝ)) ^ 2 * k ^ 2 - quad A S (A.card / (g : ℝ)) J)
        + A.card / (2 * (k : ℝ)))
    (hb : E B S (B.card / (g : ℝ)) (score G J) ≤ 3 * (k : ℝ) * B.card +
      k / (2 * (B.card : ℝ)) * ((B.card / (g : ℝ)) ^ 2 * k ^ 2 - quad B S (B.card / (g : ℝ)) J)
        + B.card / (2 * (k : ℝ))) :
    total U (score G J) ≤ 3 * (k : ℝ) * g + k / (2 * (g : ℝ)) * ((k : ℝ) ^ 2 - total U J)
      + g / (2 * (k : ℝ)) := by
  have ca : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr H.left
  have cb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr H.right
  have cg : (g:ℝ) = A.card + (B.card:ℝ) := by exact_mod_cast hg
  have hs : (A.card:ℝ)/g + (B.card:ℝ)/g = 1 := by
    rw [← add_div, cg, div_self (by positivity)]
  have e : total U (score G J) = E A S ((A.card:ℝ)/g) (score G J)
      + E B S ((B.card:ℝ)/g) (score G J) := by
    rw [H.count (score_zero G J)]
    unfold E
    linarith only [congrArg (· * total S (score G J)) hs]
  rw [e, H.parts, total_union H.sep, total_union H.ab, cross_union H.ab]
  exact (add_le_add ha hb).trans (combine_arith ca cb (by exact_mod_cast hk) cg
    (cauchy_cut hj H.ab A.card B.card))

/-- Lemma 3 and Proposition 4 in one induction. No size bound on the graph. -/
theorem estimate (bad : Bad G k) (hk : 0 < k) (h : Disjoint A S) (hS : S.card = k)
    (hj : Gram J) (ht : 0 < t) (ht' : t ≤ 1) (g : ℕ) (hg : 0 < g) (hc : A.card = g)
    (htg : t ≤ g / (k : ℝ)) :
    E A S t (score G J) ≤ 3 * (k : ℝ) * A.card +
      k / (2 * (A.card : ℝ)) * (t ^ 2 * k ^ 2 - quad A S t J) + A.card / (2 * (k : ℝ)) := by
  induction g using Nat.strong_induction_on generalizing A S J t with
  | ind g ih =>
    by_cases hgk : g ≤ k
    · exact local_estimate bad hj h hS (by omega) (by omega) ht (by rwa [hc])
    have hU : (A ∪ S).card = g + k := by rw [card_union_of_disjoint h,hc,hS]
    obtain ⟨L,R,W,H⟩ := bad.cut (show k + 2 ≤ (A ∪ S).card by omega)
    have hL := card_pos.mpr H.left
    have hR := card_pos.mpr H.right
    have hLR : g = L.card + R.card := by have := H.card; omega
    have kg : (k : ℝ) ≤ g := by exact_mod_cast le_of_not_ge hgk
    have kp : (0 : ℝ) < k := by exact_mod_cast hk
    have gp : (0 : ℝ) < g := by exact_mod_cast hg
    have lift := hj.lift S ht ht'
    have side (I : Finset V) (hi : Disjoint I W) (hp : 0 < I.card) (hl : I.card < g) :=
      ih I.card hl hi H.size lift
        (show (0 : ℝ) < I.card / (g : ℝ) by positivity)
        ((div_le_one gp).mpr (by exact_mod_cast hl.le)) hp rfl
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) kp kg)
    have e := H.combine lift hk hLR (side L H.as hL (by omega)) (side R H.bs hR (by omega))
    rw [lift_total h, hS, ← hc] at e
    apply (lift_dominates (G := G) h hj ht ht').trans
    linarith only [e]

end
end Mader

end GlobalSection

section EdgeBoundSection

/-! Section 5. The discount cancels the finite-size error exactly, and from
g = k² onward the smaller graphs pay for the entire separator. -/

open SimpleGraph Finset
namespace Mader
noncomputable section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def count : Kernel V := score G (fun _ _ => 0)

/-- Number of ordered edges (the diagonal terms have been removed). -/
def edges (U : Finset V) : ℝ := total U (count G) - U.card

lemma count_eq (i j : V) : count G i j = if GoodPair G i j then 1 else 0 := by
  simp [count,score,weight]

lemma edges_sum (U : Finset V) :
    edges G U = ∑ i ∈ U, ∑ j ∈ U, if G.Adj i j then (1 : ℝ) else 0 := by
  let d : Kernel V := fun i j => if i = j then 1 else 0
  have e : count G = fun i j => (if G.Adj i j then (1 : ℝ) else 0) + d i j := by
    funext i j
    rw [count_eq]
    by_cases h : i = j
    · subst j; simp [GoodPair,d]
    · simp [GoodPair,d,h]
  unfold edges total rect
  rw [e]
  simp [sum_add_distrib, d]

lemma edges_nonneg (U : Finset V) : 0 ≤ edges G U := by
  rw [edges_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma edges_cap (U : Finset V) : edges G U ≤ (U.card : ℝ)^2 - U.card := by
  have h : rect U U (count G) ≤ rect U U (fun _ _ => 1) := by
    apply rect_le
    intro i _ j _
    rw [count_eq]; split <;> simp
  rw [rect_const] at h
  unfold edges total
  linarith only [h]

variable {G} {U A B S : Finset V} {k g : ℕ}

lemma Cut.edges (h : Cut G k U A B S) :
    Mader.edges G U = Mader.edges G (A ∪ S) + Mader.edges G (B ∪ S) - Mader.edges G S := by
  unfold Mader.edges Mader.count
  rw [h.count (score_zero G (fun _ _ => 0)), total_union h.as, total_union h.bs, h.card,
    card_union_of_disjoint h.as, card_union_of_disjoint h.bs, h.size]
  push_cast
  ring

lemma count_discount (h : Disjoint A S) (t : ℝ) :
    E A S t (count G) = edges G (A ∪ S) - (1-t) * edges G S + A.card + t * S.card := by
  unfold E edges
  rw [total_union h,card_union_of_disjoint h,Nat.cast_add]
  ring

/-- The correction from the base case of the reciprocal estimate cancels
against precisely the discounted diagonal, even at the endpoint g = k². -/
lemma small (bad : Bad G k) (hk : 0 < k) (hg : 0 < g) (hg' : g ≤ k ^ 2)
    (hu : U.card = k + g) (hs : S ⊆ U) (hc : S.card = k) :
    edges G U - (3 * (k : ℝ) - 1) * g ≤ (1 - g / (k : ℝ)^2) * edges G S := by
  let A := U \ S
  have h : Disjoint A S := disjoint_sdiff.symm
  have ha : A.card = g := by
    unfold A
    rw [card_sdiff_of_subset hs, hu, hc]
    omega
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have gp : (0 : ℝ) < g := by exact_mod_cast hg
  have kk : (k : ℝ) ≤ (k : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
  let t := g / (k : ℝ)^2
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hg')
  have htk : t ≤ g / (k : ℝ) := div_le_div_of_nonneg_left gp.le kp kk
  have he := estimate bad hk h hc Gram.zero ht ht' g hg ha htk
  have hz : quad A S t (fun _ _ => 0) = 0 := by simp [quad,total,cross,rect]
  have heq : A ∪ S = U := sdiff_union_of_subset hs
  have cancel : k / (2 * (g : ℝ)) * (t^2 * k^2 - 0) + g / (2 * (k : ℝ)) = t * k := by
    unfold t
    field_simp
    ring
  rw [← count, count_discount h, heq, ha, hc, hz, add_assoc (3 * (k : ℝ) * g), cancel] at he
  change _ ≤ (1-t) * _
  linarith only [he]

def factor (k g : ℕ) : ℝ := max (1 - g / (k : ℝ)^2) 0

lemma factor_le (k g : ℕ) : factor k g ≤ 1 := by
  unfold factor
  apply max_le
  · exact sub_le_self _ (by positivity)
  · norm_num

lemma factor_add {a b : ℕ} (hk : 0 < k) (h : k ^ 2 ≤ a + b) :
    factor k a + factor k b ≤ 1 := by
  have he : (k : ℝ)^2 ≤ (a : ℝ) + b := by exact_mod_cast h
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : 1 ≤ a / (k : ℝ)^2 + b / (k : ℝ)^2 := by
    rw [← add_div, le_div_iff₀ (by positivity), one_mul]
    exact he
  unfold factor
  have ha : 0 ≤ a / (k : ℝ)^2 := by positivity
  have hb : 0 ≤ b / (k : ℝ)^2 := by positivity
  rcases le_total (1-a / (k : ℝ)^2) 0 with la | la <;>
    rcases le_total (1-b / (k : ℝ)^2) 0 with lb | lb <;>
    simp only [max_eq_left, max_eq_right, la, lb] <;> linarith

/-- The manuscript's stronger prescribed-set inequality (Theorem 1). -/
theorem edge_bound (bad : Bad G k) (hk : 0 < k) (g : ℕ) (hg : 0 < g)
    (hu : U.card = k + g) (hs : S ⊆ U) (hc : S.card = k) :
    edges G U - (3 * (k : ℝ) - 1) * g ≤ factor k g * edges G S := by
  induction g using Nat.strong_induction_on generalizing U S with
  | ind g ih =>
    by_cases hl : g ≤ k^2
    · exact (small bad hk hg hl hu hs hc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (edges_nonneg G S))
    have hg2 : 2 ≤ g := by
      have : 0 < k^2 := by positivity
      omega
    obtain ⟨A,B,W,H⟩ := bad.cut (show k + 2 ≤ U.card by omega)
    have hA := card_pos.mpr H.left
    have hB := card_pos.mpr H.right
    have hAB : g = A.card + B.card := by have := H.card; omega
    have left := ih A.card (by omega) hA
      (show (A ∪ W).card = k + A.card by rw [card_union_of_disjoint H.as,H.size,add_comm])
      subset_union_right H.size
    have right := ih B.card (by omega) hB
      (show (B ∪ W).card = k + B.card by rw [card_union_of_disjoint H.bs,H.size,add_comm])
      subset_union_right H.size
    have hf := mul_le_mul_of_nonneg_right
      (factor_add hk (show k^2 ≤ A.card + B.card by omega)) (edges_nonneg G W)
    apply le_trans _ (mul_nonneg (le_max_right _ _) (edges_nonneg G S))
    rw [H.edges, hAB, Nat.cast_add]
    linarith only [left,right,hf]

/-- The degree threshold allows equality, so exclusion must give a strict bound. -/
lemma strict_bound (bad : Bad G k) (hk : 0 < k) (hu : 0 < U.card) :
    edges G U < (3 * (k : ℝ) - 1) * U.card := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have up : (0 : ℝ) < U.card := by exact_mod_cast hu
  by_cases hn : U.card ≤ k
  · have nk : (U.card : ℝ) ≤ k := by exact_mod_cast hn
    apply (edges_cap G U).trans_lt
    nlinarith [mul_le_mul_of_nonneg_right nk up.le]
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  have hg : 0 < U.card - k := by omega
  have h := edge_bound bad hk (U.card - k) hg (by omega : U.card = k + (U.card-k)) hs hc
  have he := (mul_le_mul_of_nonneg_right (factor_le k (U.card - k)) (edges_nonneg G S))
  rw [one_mul] at he
  have cap := edges_cap G S
  rw [hc] at cap
  rw [Nat.cast_sub (by omega : k ≤ U.card)] at h
  nlinarith only [h, he, cap, sq_pos_of_pos kp]

lemma edges_univ [Fintype V] :
    edges G univ = ((∑ i, G.degree i : ℕ) : ℝ) := by
  rw [edges_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  have e : univ.filter (G.Adj i) = G.neighborFinset i := by
    ext j
    simp
  rw [sum_boole, e, card_neighborFinset_eq_degree]


lemma edges_eq_twice [Fintype V] :
    edges G univ = 2 * (G.edgeFinset.card : ℝ) := by
  rw [edges_univ, SimpleGraph.sum_degrees_eq_twice_card_edges]
  push_cast
  rfl

lemma edges_induce (W : Finset V) :
    edges G W = 2 * ((G.induce (↑W : Set V)).edgeFinset.card : ℝ) := by
  rw [← edges_eq_twice, edges_sum, edges_sum]
  rw [← Finset.sum_coe_sort W]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort W]
  rfl

end
end Mader

end EdgeBoundSection

universe u

/-- Mader's average-degree conjecture. A nonempty finite simple graph with
average degree at least `3k - 1` has an induced subgraph on at least `k + 2`
vertices which stays connected after any at most `k` vertices are deleted. -/
public theorem Mader.average_degree {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hd : (3 * k - 1) * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ∃ U : Finset V, k + 2 ≤ U.card ∧
      ∀ T : Finset V, T ⊆ U → T.card ≤ k → (G.induce (↑(U \ T) : Set V)).Connected := by
  by_contra bad
  have h := Mader.strict_bound (G := G) (k := k) (U := Finset.univ) bad hk
    (by rw [Finset.card_univ]; exact Fintype.card_pos)
  rw [Mader.edges_eq_twice, Finset.card_univ] at h
  have hcast := (Nat.cast_le (α := ℝ)).mpr hd
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 3 * k)] at hcast
  push_cast at hcast
  exact h.not_ge hcast

/-- The prescribed-set inequality. If no such induced subgraph exists,
twice the number of edges above the linear bound is controlled by the
edges spanned by *any* prescribed set of size `k`. The correction vanishes
at order `k + k²` and beyond. -/
public theorem Mader.prescribed_set_bound {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k g : ℕ) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (hn : Fintype.card V = k + g)
    (bad : ¬ ∃ U : Finset V, k + 2 ≤ U.card ∧
      ∀ T : Finset V, T ⊆ U → T.card ≤ k → (G.induce (↑(U \ T) : Set V)).Connected)
    (W : Finset V) (hw : W.card = k) :
    2 * (G.edgeFinset.card : ℝ) - (3 * (k : ℝ) - 1) * g ≤
      max (1 - (g : ℝ) / (k : ℝ)^2) 0 *
        (2 * ((G.induce (↑W : Set V)).edgeFinset.card : ℝ)) := by
  have h := Mader.edge_bound (G := G) (U := Finset.univ) bad hk g hg
    (by rwa [Finset.card_univ]) (Finset.subset_univ W) hw
  rw [Mader.edges_eq_twice, Mader.edges_induce, Mader.factor] at h
  exact h

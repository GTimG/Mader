module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic

/-!
# Average degree and highly connected subgraphs

All graphs are finite, simple and undirected. The degree-sum formula gives
the average-degree hypothesis in the integer form below; there is no rounding.
In the first theorem the vertex set is nonempty and `k ≥ 1`, so the subtraction
in the natural numbers is exact. In the second theorem the subtraction and
division in the estimate are over the real numbers.

Both statements spell out connectivity using Mathlib's `SimpleGraph.Connected`.
There is no extra lower bound on the size of the witness. Induced subgraphs
suffice since adding edges on the same vertices preserves connectivity, also
after any set of vertices is removed.
-/

universe u

/-- Mader's average-degree conjecture. A nonempty finite simple graph with
average degree at least `3k - 1` has an induced subgraph on at least `k + 2`
vertices which stays connected after any at most `k` vertices are deleted. -/
public theorem Mader.average_degree {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hd : (3 * k - 1) * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ∃ U : Finset V, k + 2 ≤ U.card ∧
      ∀ T : Finset V, T ⊆ U → T.card ≤ k → (G.induce (↑(U \ T) : Set V)).Connected := by
  sorry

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
  sorry

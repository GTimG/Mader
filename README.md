# Mader's connectivity conjecture

Tim Gehrunger · Lean 4 and Mathlib · [Apache-2.0](LICENSE)

We prove Mader's connectivity conjecture, stating that for every positive integer k, every finite simple graph of average degree at least 3k − 1 contains a (k + 1)-connected subgraph. In fact, we prove a slightly stronger edge bound that is attained by Mader's extremal construction for infinitely many graph orders.

Johannes Carmesin introduced me to this problem during a visit to TU Bergakademie Freiberg. It is LPBench problem P063, “Mader's Connectivity Conjecture”, whose statement had already been formalized in Lean by the LPBench team.

On 13 December 2026, I obtained the proof by running an updated version of ProofCouncil with GPT-6.3 Astra as the Author. The proof was formalized in Lean using Codex, again with GPT-6.3 Astra. On 16 December 2026, Vaibhav Bajpai independently obtained a solution, also with the help of AI.

We are currently working on an article explaining the proof.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

[LPBench P063](https://github.com/lp-bench/lp-bench/blob/936e0c03280192c57d6ece614363eb6987470efb/ProofBench/PROBLEMS/P063/P063.lean) · [LPBench paper](https://doi.org/10.5281/zenodo.24195212) · [ProofCouncil](https://github.com/eth-sri/proof-council) · [Vaibhav Bajpai](https://vaibhav-baj.github.io/)

## What is proved

All graphs are finite, simple and undirected. Write $e(G)$ for the number of
edges of $G$ and $G[U]$ for the subgraph induced by $U$. A graph is
$(k+1)$-connected if it has at least $k+2$ vertices and remains connected
after deleting any set of at most $k$ vertices.

**`Mader.average_degree` (P063).** If $n=|V(G)|\ge 1$ and
$2e(G)\ge (3k-1)n$, there is a set $U$ such that $G[U]$ is
$(k+1)$-connected. Taking the subgraph induced loses nothing: adding edges
on the same vertices preserves connectivity after every allowed deletion.

**`Mader.prescribed_set_bound` (stronger result).** Suppose $G$ has $k+g$
vertices, where $g\ge 1$, and contains no $(k+1)$-connected subgraph.
Then for **every** set $W$ of $k$ vertices,

$$
2e(G)-(3k-1)g \le
\max\left\{1-\frac{g}{k^2},0\right\}\cdot 2e(G[W]).
$$

For $n\ge k^2+k$ the correction vanishes, giving $2e(G)\le (3k-1)(n-k)$.
This gives the large-order clause of [Carmesin's Conjecture 8.4](https://arxiv.org/abs/2003.00942),
not its proposed exact extremal function below that threshold.
For all $n>k$, the correction is at most $k(k-1)<(3k-1)k$, so
$2e(G)<(3k-1)n$. For $1\le n\le k$ the elementary bound on the number
of edges suffices. Thus the average-degree theorem includes equality.

## How the proof works

If no highly connected subgraph exists, we can split a sufficiently large
induced subgraph along a separator of size $k$. When we add the edge counts
on the two sides, we count the separator's edges twice. The difficulty is that
the next separator need not be the set whose edges we want to control.

The proof keeps the prescribed set free throughout the induction. It first
estimates a weighted sum over ordered pairs, including diagonal pairs.
The Lean argument uses a deterministic inequality in a scale parameter
in place of the manuscript's random weights, and a positive semidefinite
kernel in place of auxiliary vectors. For $1\le g\le k^2$, choosing the
discount $t=g/k^2$ cancels the error against the diagonal contribution.
For larger graphs, applying the bound to both sides with their common
separator as the prescribed set pays for the overlap.

In [Solution.lean](Solution.lean), see `Bad.cut` for the separation,
`estimate` for the weighted induction, `small` for the cancellation,
and `edge_bound` and `strict_bound` for the final argument.

## Relation to LPBench

The original Lean proof targeted the benchmark statement. This standalone
version uses Mathlib directly and does not import LPBench. It restates P063
rather than reproducing the benchmark declaration verbatim:

- The degree-sum identity converts the benchmark's rational average degree
  to the integer inequality above. The empty graph has average degree zero
  in the benchmark, so it cannot meet the hypothesis when $k\ge 1$.
- Vertex sets are represented by finite sets. Decidable equality on vertices
  can always be supplied classically. We spell out the size and deletion
  conditions instead of using the benchmark's `IsVertexConnected` predicate.

The comparison here checks both declarations against [Challenge.lean](Challenge.lean).
It does not check a separate equivalence theorem against the LPBench library.
The prescribed-set bound is an additional result, not part of P063.

## Verification

With [Elan](https://github.com/leanprover/elan) installed, from the repository root:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --paranoid
```

The Comparator command uses the [configuration](comparator.json) at the
repository root and requires a supported sandbox environment. The toolchain
is Lean 4.36.0; the direct dependency is a pinned Mathlib revision.
The two `sorry` placeholders in the challenge specify the tasks. The solution
does not import the challenge and contains no proof holes. The only axioms
reported for each result are `propext`, `Classical.choice` and `Quot.sound`.

ProofCouncil's critic reviews were automated. Kernel checks verify the Lean
proofs against the stated types, not the correspondence of those types with
the literature. No independent human review of this Lean port is claimed.

## Mathematical background

- W. Mader, *Connectivity and edge-connectivity in finite graphs*, in
  *Surveys in Combinatorics* (1979), pp. 66–95. Origin of the conjecture.
- A. Bernshteyn and A. Kostochka, [On the number of edges in a graph with no
  $(k+1)$-connected subgraphs](https://arxiv.org/abs/1504.03758), §1.
  Mader's example and the large-order edge conjecture.
- J. Carmesin, [Large highly connected subgraphs in graphs with linear average
  degree](https://arxiv.org/abs/2003.00942), Sublemma 6.19 and Conjecture 8.4.
  Earlier balancing argument and the proposed threshold $k^2+k$.
- M. Krone, [Sufficient average degree conditions for the existence of large
  highly connected subgraphs](https://arxiv.org/abs/2511.08256v2), introduction
  and Lemma 2. Average-degree formulation and a vector balancing inequality.
  We do not impose a further lower bound on the order of the witness.

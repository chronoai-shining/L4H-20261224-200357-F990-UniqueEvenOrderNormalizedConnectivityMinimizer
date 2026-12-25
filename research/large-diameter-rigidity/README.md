# The large-diameter case of the balanced cone conjecture

Liu, Sun and Das conjecture that the cone over two disjoint cliques of orders $s$ and $s+1$ uniquely minimizes the sum of normalized algebraic connectivities among connected graphs of order $2s+2$. This checkpoint proves strict separation from a connected competitor when its complement is connected and some pair of vertices has graph distance at least four. [Conjecture 5.1](https://arxiv.org/pdf/2612.32121v1#page=14) [Earlier argument and formal lemmas](https://github.com/lean4human/L4H-20261224-200357-F990-UniqueEvenOrderNormalizedConnectivityMinimizer/issues/2)

Put $N=2s+1$. A test vector on the cone takes values $s+1$ and $-s$ on the two cliques and zero at the hub. Subtracting its degree-weighted mean keeps the edge energy fixed and gives the upper bound

$$
U_N=\frac{2(N+1)}{(N-1)(N+2)}
$$

for the cone's normalized gap. Its complement has an isolated vertex and contributes zero under the admitted convention.

A shortest path between the extrema of a real mean-zero vector bounds its squared range by the path length times the graph's total edge energy. The squared range also bounds four times the mean square. These estimates give an ordinary gap of at least $4/[N(N+1)]$ for the competitor. If two distinct vertices in its complement were neither adjacent nor joined by a two-edge path, they would form a dominating edge in the competitor, forcing its diameter to be at most three. Thus the complement has ordinary gap at least one, which Lean proves by minimizing the ordinary Rayleigh quotient and evaluating the resulting eigenvector at its extrema.

The normalized lower estimate from Liu, Sun and Das, Lemma 2.5, then yields the lower bound

$$
\frac2N+\frac{2\mu}{N-1+\mu},\qquad \mu=\frac4{N(N+1)}.
$$

This exceeds $U_N$ for $N\ge3$. Lean proves the strict comparison in `Cone.balanced_cone_strict_below_large_diameter`. A second unconditional comparison, `Cone.balanced_cone_strict_below_disconnected_complement`, covers disconnected complements with no isolated vertex. Their components each have at most $n-2$ vertices. Summing the complete-graph energy bound over those components gives an ordinary gap of at least two for the competitor.

For orders at least six with both diameters at most three, `Cone.balanced_cone_strict_below_short_diameters` proves strict separation from the ordinary Laplacian Nordhaus–Gaddum bound as an explicit hypothesis. Einollahzadeh and Karkhaneei proved that bound in their paper, and Liu, Sun and Das cite it as Theorem 2.4. The Lean theorem takes the inequality as a hypothesis. In order four, `Cone.balanced_cone_strict_below_both_connected_order_four` proves strict separation whenever both graphs are connected. A kernel-checked enumeration of the 64 labelled graphs shows that both graphs in this case are paths. A sum of squares gives an ordinary gap of at least $7/12$ for each path.

For a graph with a universal vertex, `Cone.universal_rigidity_below_threshold` identifies the candidate up to graph isomorphism whenever its normalized gap is at most the candidate’s threshold. The proof attains the normalized Rayleigh minimum, translates the vector so its restriction off the hub has mean zero, and transfers the resulting energy bound to the two sign cliques.

`Cone.full_target_of_ordinary_laplacian_sum` assembles the cases into the original minimization and uniqueness statement. Its explicit hypothesis is the ordinary Laplacian sum inequality for pairs of connected graphs in orders at least six. Einollahzadeh and Karkhaneei proved that inequality in print. The Lean development also verifies the product-of-differences argument for the case in which the two ordinary minimizing vectors have ranges at most one. The general ordinary Laplacian inequality remains the step needed to remove the hypothesis in Lean. [Einollahzadeh and Karkhaneei, Theorem 1](https://arxiv.org/abs/1901.02047)

## Replay

Run from the repository root with the pinned Lake dependencies installed.

```sh
repo=$(pwd)
work=$(mktemp -d)
cd lean/environment
lake env sh -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  dir="$2/research/large-diameter-rigidity"
  target="$2/lean/targets/proposition"
  lean --trust=0 --root="$target" -o "$1/Target.olean" "$target/Target.lean" || exit
  for part in ConeScalar ConeFinite ConeEnergy ConeDiameter ConePathEnergy ConeStationary ConeTwoSteps ConeLargeDiameter ConeCandidateBound ConeDisconnectedComplement ConeSmallDiameter ConeOrderFour ConeSignRigidity ConeUniversalEnergy ConeUniversalIso ConeNormalizedMinimum ConeUniversalRigidity ConeFinalReduction ConeOrdinaryGapProduct ConeSquareLocal; do
    lean --trust=0 --root="$dir" -o "$1/$part.olean" "$dir/$part.lean" || exit
  done
  leanchecker ConeSquareLocal && leanchecker ConeOrdinaryGapProduct
' sh "$work" "$repo"
```

The proof code uses the repository's Apache 2.0 license. The new explanation is available under CC BY 4.0.

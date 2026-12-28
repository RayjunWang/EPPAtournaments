# Extending partial automorphisms of tournaments

[![Lean verification](https://github.com/RayjunWang/EPPAtournaments/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/RayjunWang/EPPAtournaments/actions/workflows/lean.yml)

**Finite tournaments have coherent EPPA.** Every finite tournament $A$ has a finite induced extension $C$ in which all partial automorphisms of $A$ extend. The extensions can be chosen at once so that for every pair of isomorphisms $p:D\to E$ and $q:E\to F$ between induced subtournaments,

$$
\Phi(q\circ p)=\Phi(q)\circ\Phi(p)
$$

as automorphisms of the entire tournament $C$.

| Result | Lean statement | Proof | Prove2Me |
| --- | --- | --- | --- |
| Ordinary EPPA | [finite_tournament_eppa](EPPATournaments.lean#L11) | [Proof guide](docs/Proof.md) · [Lean source](EPPATournaments/Solution.lean) | [Accepted](https://prove2.me/theorems/41f0bffb-535d-5f12-bfec-3b2a4daeb99b) |
| Coherent EPPA | [finite_tournament_coherent_eppa](EPPATournaments.lean#L19) | [Proof guide](docs/Coherent.md) · [Lean source](EPPATournaments/Coherent.lean) | [Accepted](https://prove2.me/theorems/9193fa68-ab80-5c71-840c-94a5a7261af0) |

The two proofs share the same pinned Mathlib environment. The [offline guide to ordinary EPPA](docs/Proof.html) also links each step to the Lean source.

## Statements

A tournament is a loopless directed graph with exactly one directed edge between each pair of distinct vertices. A partial automorphism is an isomorphism between two induced subtournaments. An injection from a subset into the whole vertex set describes such an isomorphism onto its image when it preserves and reflects all arrows.

### Ordinary EPPA

The declaration `TournamentEPPA.finite_tournament_eppa` has the following type in the `TournamentEPPA` namespace.

```lean
theorem finite_tournament_eppa {A : Type} [Finite A] (r : A → A → Prop)
    (hr : IsTournament r) :
    ∃ (B : Type) (_ : Finite B) (s : B → B → Prop) (e : A ↪ B),
      IsTournament s ∧ (∀ x y, s (e x) (e y) ↔ r x y) ∧ ExtendsAll r s e
```

[`ExtendsAll`](Definitions/Def_TournamentEPPA_Basics.lean) quantifies over every domain `D : Set A` and every arrow-preserving and arrow-reflecting injection `p : D ↪ A`. Only the permutation of `B` extending `p` depends on that choice. Empty vertex sets and empty domains are included.

### Coherent EPPA

The theorem `TournamentEPPA.finite_tournament_coherent_eppa` quantifies over one assignment `Φ` for all pairs of subsets and all isomorphisms between them. In Lean, the intermediate type `E` in `p : D ≃ E` and `q : E ≃ F` expresses the exact range and domain condition. The composition law holds for every `z : C`, even outside the embedded tournament.

The proof of [`TournamentEPPA.Coherence.upgrade`](EPPATournaments/Coherent.lean#L234) starts with **any** ordinary witness. It embeds that witness diagonally in a power and makes the prescribed extensions compose by using shifts of the coordinates. See the [construction and the cancellation identity](docs/Coherent.md).

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root run

```sh
sh verify.sh
```

The first run fetches the pinned dependencies and requests cached builds only for the imported Mathlib modules and their dependencies. The script builds the project, checks both expanded statements and verifies their transitive axiom reports. To also replay the proofs in a fresh Lean kernel, run

```sh
sh verify.sh --fresh
```

The [GitHub Actions workflow](.github/workflows/lean.yml) runs `sh verify.sh --fresh` on pushes, pull requests, and manual runs. It also checks that the build leaves the dependency pins unchanged.

You can also run the checks manually. The first command below fetches the full Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true verification/Check.lean
lake env leanchecker --fresh --verbose EPPATournaments
```

The project pins Lean `v4.33.1` and [Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). All project definitions and proofs are included. No Prove2Me account or other local checkout is required.

[The verification file](verification/Check.lean) expands the tournament axioms, the extension conditions and the composition law. It checks that each theorem depends on exactly `propext`, `Classical.choice` and `Quot.sound`.

To use either theorem from another Lean file in the project, write

```lean
import EPPATournaments

#check TournamentEPPA.finite_tournament_eppa
#check TournamentEPPA.finite_tournament_coherent_eppa
#print axioms TournamentEPPA.finite_tournament_coherent_eppa
```

## The ordinary construction

The construction realizes the partial maps on marked points in a finite group action of odd order. Such an action admits an invariant tournament orientation because no group element can exchange two distinct points. The requests between directed edges ensure that the orientation can agree with the input tournament on all the marked points.

The main step constructs a finite coloring of a compact graph. Polynomial interpolation bounds the number of colors independently of which edges are removed. That bound lets us choose the group moves before choosing a cut, then restore the missing edges. See the [seven-step proof guide](docs/Proof.md) for the argument.

| Lean declaration | Purpose |
| --- | --- |
| [`EPPA.Product.base_potential`](EPPATournaments/Solution.lean#L688) | Integrate locally constant increments in finite odd-order groups. |
| [`EPPA.Graph.Part.recolor`](EPPATournaments/Solution.lean#L2333) | Bound the palette in terms of the largest fiber. |
| [`EPPA.Graph.Part.Zones.contradiction`](EPPATournaments/Solution.lean#L2993) | Restore deleted edges and rule out a minimal collision. |
| [`EPPA.Graph.Part.lifting`](EPPATournaments/Solution.lean#L3014) | Obtain a separating coloring from the condition on ordered pairs. |
| [`EPPA.Tournament.all_layers`](EPPATournaments/Solution.lean#L3116) | Descend through the sizes of subtournaments. |
| [`EPPA.Tournament.table`](EPPATournaments/Solution.lean#L3225) | Extract the finite action on words. |
| [`EPPA.finite_tournament_eppa`](EPPATournaments/Solution.lean#L3262) | Orient the action and construct the finite witness. |

## Provenance

The problem is stated in [Etedadialiabadi and Gao, *Extension properties for partial permutations*, Problem 1.1](https://arxiv.org/pdf/2610.04870#page=2), following [Herwig and Lascar, Section 6](https://doi.org/10.1090/S0002-9947-99-02374-0).

Prove2Me accepted the [direct Lean proof](https://prove2.me/theorems/41f0bffb-535d-5f12-bfec-3b2a4daeb99b) on 28 December 2026. [`EPPATournaments/Solution.lean`](EPPATournaments/Solution.lean) is byte-for-byte identical to the accepted file. [`EPPATournaments.lean`](EPPATournaments.lean) exposes it under the published theorem name, using the included [tournament definitions](Definitions/Def_TournamentEPPA_Basics.lean). The [verification record](docs/submission.json) gives the submission ID and source digest.

The coherence condition follows [Siniora and Solecki, Definitions 1.2–1.3](https://e.math.cornell.edu/people/ssolecki/papers/SinioraSolecki.pdf#page=2). Prove2Me also accepted the [coherent theorem](https://prove2.me/theorems/9193fa68-ab80-5c71-840c-94a5a7261af0) on 28 December 2026. Its [receipt](docs/coherent-submission.json) records the proved ordinary theorem as a dependency. To reproduce the exact accepted coherent file for the Prove2Me environment, run

```sh
python3 verification/prove2me.py > solution.lean
```

The generated file uses the platform module for the proved ordinary theorem. The regular repository build uses the included ordinary proof and needs no generated file.

The verification concerns the formal finite theorems. Independent mathematical review is a separate process.

## License

This project is licensed under the [Apache License 2.0](LICENSE).

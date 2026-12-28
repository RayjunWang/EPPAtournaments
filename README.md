# Extending partial automorphisms of tournaments

[![Lean verification](https://github.com/RayjunWang/EPPAtournaments/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/RayjunWang/EPPAtournaments/actions/workflows/lean.yml)

**Every finite tournament has a finite induced extension in which all its partial automorphisms extend to automorphisms.** The same extension and embedding work for every partial map. This is the extension property for partial automorphisms (EPPA) for finite tournaments.

[Theorem in Lean](EPPATournaments.lean) · [Proof guide](docs/Proof.md) · [Accepted proof](EPPATournaments/Solution.lean) · [Prove2Me](https://prove2.me/theorems/41f0bffb-535d-5f12-bfec-3b2a4daeb99b)

For an offline reader, open [docs/Proof.html](docs/Proof.html) in a browser after cloning. The explanation links directly to the corresponding Lean declarations in the same file.

## Statement

A tournament is a loopless directed graph with exactly one directed edge between each pair of distinct vertices. A partial automorphism is an isomorphism between two induced subtournaments. An injection from a subset into the whole vertex set describes such an isomorphism onto its image when it preserves and reflects all arrows.

The declaration `TournamentEPPA.finite_tournament_eppa` has the following type in the `TournamentEPPA` namespace.

```lean
theorem finite_tournament_eppa {A : Type} [Finite A] (r : A → A → Prop)
    (hr : IsTournament r) :
    ∃ (B : Type) (_ : Finite B) (s : B → B → Prop) (e : A ↪ B),
      IsTournament s ∧ (∀ x y, s (e x) (e y) ↔ r x y) ∧ ExtendsAll r s e
```

[`ExtendsAll`](Definitions/Def_TournamentEPPA_Basics.lean) quantifies over every domain `D : Set A` and every arrow-preserving and arrow-reflecting injection `p : D ↪ A`. Only the permutation of `B` extending `p` depends on that choice. Empty vertex sets and empty domains are included.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root run

```sh
sh verify.sh
```

The first run fetches the pinned dependencies and requests cached builds only for the imported Mathlib modules and their dependencies. The script builds the project, checks the expanded statement and verifies the transitive axiom report. To also replay the proof in a fresh Lean kernel, run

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

[The verification file](verification/Check.lean) expands both tournament axioms and the extension condition. It checks that the theorem depends on exactly `propext`, `Classical.choice` and `Quot.sound`.

To use the theorem from another Lean file in the project, write

```lean
import EPPATournaments

#check TournamentEPPA.finite_tournament_eppa
#print axioms TournamentEPPA.finite_tournament_eppa
```

## How the proof works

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

The verification concerns the formal finite theorem. Independent mathematical review is a separate process.

## License

This project is licensed under the [Apache License 2.0](LICENSE).

# Harmonious labellings of sufficiently large trees

Let T be a tree with m edges. Can we label its vertices with the residues
modulo m so that every label occurs and all m edge sums are different?
[Graham and Sloane](https://doi.org/10.1137/0601045) asked this for every
tree with at least one edge. This project proves the asymptotic statement.

> There exists an absolute N ≥ 2 such that every finite tree on at least
> N vertices admits a harmonious labelling.

The threshold is uniform over the maximum degree, including trees where
a single vertex is adjacent to almost all the others. Earlier work of
[Müyesser and Pokrovskiy](https://arxiv.org/abs/2509.05280) treats bounded
degree. The proof here gives no numerical value of N. The conjecture for
all tree sizes remains outside the scope of this submission.

## Statement and verification

[Challenge.lean](Challenge.lean) contains the single statement of record,
`PalomarHarmoniousTrees.sufficiently_large_trees_are_harmonious`.
It imports only Mathlib. The graph is a `SimpleGraph` on an arbitrary
finite vertex type. Its tree predicate is Mathlib's `IsTree`.

* A labelling maps vertices onto `ZMod G.edgeSet.ncard`. A tree has one
  more vertex than edge, so exactly one label is used twice.
* If two adjacent pairs have equal endpoint sums, they give equal
  unordered pairs. Reversing an edge does not create a new edge. Since
  there are m residues and m edges, every residue occurs once as a sum.

[Solution.lean](Solution.lean) imports the proof in
[HarmoniousTrees.lean](HarmoniousTrees.lean). The proof is independent of
the Challenge file. The only deliberate `sorry` in the repository is in
the Challenge statement. The [Comparator configuration](comparator.json)
allows `propext`, `Classical.choice` and `Quot.sound`.
The accompanying theorem `HarmoniousTrees.harmonious_trees_exact_counts`
proves the counting consequences above.

With Lean 4.36.0 and the pinned Mathlib dependencies, run the following
commands from the repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Solution.lean
```

To compare both statements in the toolchain's sandbox, use a Linux
installation with bubblewrap available.

```sh
lake comparator --config comparator.json
```

### Local verification

On 15 December 2026, Lean 4.36.0 compiled the 855 modules in this
project on Windows. The Solution axiom report listed only `propext`,
`Classical.choice` and `Quot.sound`. The Challenge and Solution were
exported separately with `leanexport`. Lake's `compareAt` and
`checkAxioms` checks passed. Lean's kernel and NanoDa accepted the
Solution export. In a negative control, the axiom check rejected the
Challenge's unproved statement when used in place of the Solution.

The con-ron supplied with 4.36.0 hit the local memory limit. The
[secondary checker release selected by Palomar](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/checker-revisions.json)
for this source toolchain was 4.37.0-rc2. Both con-ron and con-leche
from that Windows release accepted the exports in verified comparison
mode. These local checks are separate from Palomar's Linux verification
and editorial review.

## Reading the proof

1. [Main](HarmoniousTrees/Main.lean) defines harmonious labellings and the
   indexed theorem on `Fin n`. [FiniteStatement](HarmoniousTrees/FiniteStatement.lean)
   passes to arbitrary finite types. The edge count of a tree gives the
   modulus n − 1.
2. [Reduction](HarmoniousTrees/Compact/Reduction.lean) proves the rainbow
   result away from stars from three inputs. [QuotaBound](HarmoniousTrees/Compact/QuotaBound.lean)
   and [HubProfile](HarmoniousTrees/Compact/HubProfile.lean) explain how the
   cases arise from a hypothetical sequence of counterexamples.
3. With many nonleaves, [LastCase](HarmoniousTrees/Compact/DenseLastCase.lean)
   splits by the number of distinct leaf parents. [LeafBranch](HarmoniousTrees/Compact/DenseLeafBranch.lean)
   handles many such parents. [PathBranch](HarmoniousTrees/Compact/DensePathBranch.lean)
   uses disjoint paths in the other case. The root module combines the cases
   in `CompactDense.dense_completion`.
4. [PaletteFlatCompletion](HarmoniousTrees/Compact/PaletteFlatCompletion.lean)
   handles a sufficiently large quota in the tail of the sorted list of
   leaf counts. In the remaining sequences, a bounded number of parents
   account for almost all leaves.
5. [HubDispatch](HarmoniousTrees/Compact/HubDispatch.lean) separates bounded
   and growing numbers of nonleaves. [HubBranches](HarmoniousTrees/Compact/HubBranches.lean)
   combines the growing cases proved in [WindowMulti](HarmoniousTrees/Compact/WindowMulti.lean)
   and [RemainingCases](HarmoniousTrees/Compact/RemainingCases.lean).
6. The resulting `rainbow_beyond_star` gives a rainbow bijection for trees
   with a fixed minimum deficit from a star. [RootedInteger](HarmoniousTrees/RootedInteger.lean)
   supplies the rooted integer construction for the trees close to a star.
   [FiniteStatement](HarmoniousTrees/FiniteStatement.lean) combines the
   two results. The root module gives the final theorem and corollary.

## Relation to the manuscript

This project formalizes Theorem 1.2 (`thm:main`) of *Graham–Sloane
conjecture for large trees*. The manuscript was simplified during formal
verification. The statement of Theorem 1.2 remained unchanged.
[The metadata](formalization.yaml) identifies the manuscript by its SHA-256
digest.

The Lean proof treats trees close to a star separately and uses a dense
exponent of 10⁻⁹ in place of 10⁻³. It proves Theorem 1.2 in full. The
unrestricted rainbow bijection of Theorem 1.3 and the linear integer span
bound of Theorem 1.4 are outside the scope of this formalization.

## Provenance and review

Matija Bucic is the formalization author and responsible maintainer. He
supplied the manuscript and directed the formalization. ChatGPT contributed
to the mathematical development. OpenAI Codex developed the Lean proofs,
checked the statement against the manuscript and prepared the project.
The review recorded here is a self-assessment. No independent
human review is claimed. The project uses Lean and Mathlib and does not
build on a separate formalization of this theorem. No claim of priority
is made.

The submitted source is licensed under [Apache-2.0](LICENSE).

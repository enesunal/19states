# Guide to the Lean formalization

[Overview](../README.md) · [Reproduction instructions](Reproduction.md) · [Verification script](../Verify.lean)

## Problem

At matching forks compare both children. Two leaves give a clean
terminal C. A leaf opposite a fork gives a disagreement D. One move
changes `((x y) z)` to `(x (y z))` or back at the same address in both
snapshots. A wholly clean subtree costs one comparison. Elsewhere each
terminal and each join costs one. With F remaining terminals this costs
2F − 1. The goal is the fewest moves to *any* reachable layout with the
lowest price.

For example, `(C ((C ((C D) C)) C))` starts at price 11. It needs five
turns to achieve its minimum price. See [the test](../Verify.lean).

## Structural characterization with 19 states

Contract maximal clean subtrees. A gap is active exactly between
adjacent clean terminals. Both outside gaps are passive. Each terminal
sees its tag and its two gap marks. Each join receives the child labels
and returns a label and a signed integer charge. The total adds the
charges and a final adjustment determined by the root label. Transitions
cannot inspect the running total. For the structural theorem, a label determines its
two endpoint marks on every occurring fragment.

| Left | Right | Required labels |
| --- | --- | ---: |
| Passive | Passive | 1 |
| Passive | Active | 2 |
| Active | Passive | 2 |
| Active | Active | 14 |

Both results concern this additive interface. They make no claim about
unrestricted programs, distance to a prescribed target tree, runtime
bounds, or the full profile of intermediate prices.

## Proof of the structural theorem

All names are in namespace `Rotation`.

* [Layout](../Rotation/Layout.lean) defines unit turns, refresh price and an
  invariant lower bound of one terminal plus the passive internal gaps.
  [Snapshots](../Rotation/Snapshots.lean) proves that synchronized routes
  project and lift at the same length. Its `exact_minimum` applies to
  every pair of snapshots.
* [Table](../Rotation/Table.lean) and [Score](../Rotation/Score.lean) give
  executable labels of type `Fin 19` and distances of type `Nat`.
  [Rules](../Rotation/Rules.lean) and [Local](../Rotation/Local.lean) check
  the finite equations. Thirteen profiles describe the outside charge
  adjustment in the proof. They add no labels to the evaluator.
* [Weight](../Rotation/Weight.lean) and [Descent](../Rotation/Descent.lean)
  lift the local turn bound through arbitrary enclosing trees. Either a
  child supplies an improving turn or the finite top configurations
  identify a root turn or force the score to stop at the outside root.
  [Distance](../Rotation/Distance.lean) proves `exact_distance` by induction
  on the score, with a separate bound for all competing paths.
* [Model](../Rotation/Model.lean) defines an arbitrary `Machine α`. Equal
  labels for fragments with matching end terminals force a constant
  difference in total charge under substitution into valid contexts.
  [Probes](../Rotation/Probes.lean) and [Checks](../Rotation/Checks.lean)
  certify 115 witness substitutions on 101 distinct trees. All 93 same-mark pairs violate this
  constant-difference condition in two contexts. The other pairs
  already differ in their marks.
* [Upper](../Rotation/Upper.lean) realizes every label and proves correctness
  of the explicit machine. [Minimum](../Rotation/Minimum.lean) proves
  `exactly_nineteen` and `smaller_fails`. The lower bound counts only
  labels used in contracted inputs, even if the machine's label type is
  infinite.

### What the states record

[Coordinates](../Rotation/Coordinates.lean) reconstructs the transition table
from two endpoint levels in {0, 1, 2} and an optional flag. There are nine
ordinary records. A left flag is possible for (2,1) and (2,2), and a right
flag for (1,2) and (2,2). These 13 records and the six simpler cases give
all 19 states. Each record also describes one outside profile. Reflecting
a sibling and using the same join rule generates the profile passed down
to the other child.

### Why 12 terminals are necessary and sufficient

[Readout](../Rotation/Readout.lean) recovers each record from differences
of answers in small contexts. [Twelve](../Rotation/Twelve.lean) also compares
both sibling orders for a clean terminal against each record. If they
carry one label, both orders accumulate the same charge. For example,
swapping representatives 5 and 14 produces states 8 and 10. One more
clean terminal on each side exposes different answers on two inputs of
size 11.

[Eleven](../Rotation/Eleven.lean) redirects every output 12 to 15 in the
structural evaluator, preserving all endpoint marks. A 24-entry induction
invariant proves that this 18-label machine answers every input through
11 terminals correctly. Redirecting the corresponding packed label gives
a 16-label distance machine with the same guarantee. The theorem
`Finite.structural_threshold` combines the bounds. It counts terminals
after contraction.

## Separate reduction to 17 states

If a caller needs only the distance, the evaluator can reuse two labels.
Terminals still receive their gap marks. A join sees only two labels and
adds its charge exactly as before. In [the model](../Rotation/Model.lean),
the required property changes from `Machine.Correct` to `Machine.Accurate`.

| Structural labels | Endpoint pairs | Shared computational label |
| --- | --- | ---: |
| 0 and 5 | passive–passive and active–active | 3 |
| 1 and 3 | passive–active and active–passive | 1 |

For example, a single clean terminal gets computational label 3 both
when neither gap is active and when both are active. No function of
that label can recover which pair occurred. The theorem
`Free.no_decoder` proves this for every possible decoder.

### Why 17 suffice

Contraction removes joins of two clean subtrees. This rules out the
ambiguous combinations that would otherwise prevent label sharing.
[Free](../Rotation/Free.lean) checks all 260 structural label pairs allowed
by the compatibility and contraction rules. Induction then proves that
the reduced evaluator preserves the accumulated charge and returns the
mapped label at every node of every contracted input.

The [17-by-17 table](../Rotation/Table17.lean) imports only `Std`.
The evaluator `Free.small` uses it directly. The 19-state evaluator
serves as a reference in the proof.

### Why 16 cannot suffice

[Seventeen](../Rotation/Seventeen.lean) selects 17 witness fragments.
For witnesses with matching marks, the original context substitutions
still distinguish the labels. For different marks, the proof must rule
out sharing without asking a decoder for those marks.

[Drift](../Rotation/Drift.lean) tracks the difference between a competitor's
accumulated charge and the reference charge. Closing a fragment inside
a fixed context determines that difference once the reference label,
competitor label and last terminal are fixed. A finite set of labels
therefore gives a uniform bound. If two witnesses share a label, repeated
joins can force the difference between their offsets to grow without
bound. For the reference pairs (2,3) and (2,4), swapping the two
pieces gives equal initial offsets. Repeated joins then charge zero
in one order and three in the other.

Together these arguments prove `Rotation.Free.exactly_seventeen`.

### A finite test for 16-state machines

[Finite](../Rotation/Finite.lean) proves `Rotation.Finite.smaller_fails`.
A machine using at most 16 labels must give a wrong answer on some
contracted input of at most 14 terminals, even without an endpoint decoder.
This second proof does not require an unbounded family of tests.

* [Fragment](../Rotation/Fragment.lean) tracks the size, reference label and
  charge difference of each fragment. [Tests](../Rotation/Tests.lean) verifies
  short closing contexts that distinguish labels or force equal offsets.
* [Packing](../Rotation/Packing.lean) proves that a list of 17 pairwise
  incompatible observations needs 17 labels. [Certificates](../Rotation/Certificates.lean)
  applies this argument in 42 rows. A row may use only earlier exclusions.
* [Exchange](../Rotation/Exchange.lean) handles the two opposite-mark cases.
  Four bracketings force four different labels by their charge differences.
  Thirteen more labels are required by the other representatives.

The bound concerns the existence of a counterexample for each smaller
machine. Passing the tests alone does not certify an arbitrary larger machine.

## A change of moves

Allow a unit-cost exchange of the two children at any common fork in
both snapshots, called a *twist*. The initial gap marks and the additive
interface stay fixed. We again minimize refresh price over all reachable
layouts and then minimize the number of moves to that price.

[Twists](../Rotation/Twists.lean) starts with a disagreement D at depth 0.
At positive depth i, the probe consists of i nested right branches with
a D on each left child and a C at the end. Each probe alone has distance
zero. Placing one C to its left still gives distance zero under rotations.
With twists, the new minimum price requires the two C terminals to meet.
The shortest route has one twist and i rotations for i positive. At depth
zero the distance stays zero.

[Swap](../Rotation/Swap.lean) lifts the calculation to pairs of snapshots.
All probes have the same two passive marks in both tests. A repeated
label would force the same answer after adding the C because the final
adjustment already fixes the probe's accumulated charge. Consequently
no finite bank works, even for distance alone. For b labels the proof
gives 2(b+1) tests with at most b+2 contracted terminals each. In
particular 40 tests of at most 21 terminals suffice for 19 labels.
See `Rotation.Swap.finite_obstruction` and `Rotation.Swap.no_finite_bank`.

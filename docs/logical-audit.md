# What can a Proof Atlas diagram establish?

Logical audit of the local reader at add5bbf, 25 December 2026.
The public release is b83852a. The numerical results below refer to the
local audit. No consistency claim about Lean follows from a finite audit.

## 1. There are several objects called a proof

Fix an environment E, including its declarations and axioms. A checked judgment
E ; Γ ⊢ t : P says that t inhabits P in context Γ. An occurrence is a path
in a particular stored t. A mathematical explanation is a different object,
a selection of reasons meant to justify P to some audience. An explanation
of how an agent found t requires still other evidence.

Let V(t) be the complete visual representation, including its archive. Let
D decode it. Consider the following two demands.

1. D(V(t)) recovers which local hypothesis the term used.
2. Definitionally equal proofs have identical complete representations.

They are jointly impossible. In context P : Prop, h : P, k : P, take t = h
and u = k. They refer to different binders. By proof irrelevance they are
definitionally equal. Demand 2 gives the same input to D, but demand 1
requires different outputs. This argument concerns a hypothetical pair of
requirements. The research program already distinguishes several layers.

I checked the following examples using Lean 4.33.1. The equality needs no axioms.

~~~lean
theorem byLeft (P : Prop) (h k : P) : P := h
theorem byRight (P : Prop) (h k : P) : P := k
theorem sameProof (P : Prop) (h k : P) :
    byLeft P h k = byRight P h k := rfl
#print axioms sameProof
~~~

Consequently proof equality is too coarse to define sameness of argument.
A useful taxonomy can identify renaming of a binder, keep distinct premise
choices, and allow several justifications for the same statement. It must
define these decisions explicitly. A quotient view may merge cases, provided
its expansion has access to a separate record of which case was chosen.

See [Lean's type system](https://lean-lang.org/doc/reference/latest/The-Type-System/)
and the project's [composition measurements](composition.md).

## 2. A test of semantic preservation failed

For the supported arithmetic fragment, require that evaluating the visual
translation under any permitted valuation agrees with evaluating the Lean
expression. The current reader and polynomial test fail this requirement.

~~~lean
theorem signedOne : (-(1:Int))^2 + 1^2 = 2 := by decide
~~~

I compiled this theorem, exported it with src/proof_atlas/Export.lean,
and passed type/fn/arg through formula in proof-flow.js. The result was
`((−(1) ^ 2) + (1 ^ 2))`. The checker in tests/check_sums.py translates it
to Python arithmetic, where the exponent binds more tightly than unary
minus. It parsed the constant as zero and cancels returned True for the
single term. The same test with variable x erased 2x². This is a false
acceptance by an arithmetic subcheck. No false Lean theorem was accepted.

I scanned emitted signed terms and available goal sides for a directly
negated power base, allowing nested parentheses. The seven batches contained
148, 206, 260, 399, 263, 320 and 316 signed terms. No such pattern was
found. This does not test every intermediate display or validate the parser.

A separate compiled test exposed loss of the operation dictionary.

~~~lean
local instance : HMul Int Int Int := ⟨fun _ _ => 0⟩
theorem unusual : ((2:Int) * (3:Int)) = 0 := by decide
~~~

The left side displayed as `(2 × 3)` and the checker computed six.
This intentionally lies outside the standard real workbook fragment.
It is a counterexample to generalizing the rendering rule to arbitrary Lean.
The actual arithmetic tests restrict source selection. A trusted translation
must check the operators and instances it accepts, preserve binder identity
and reject unsupported cases. A rendered string should never be its input.

## 3. The same word can hide different judgments

| Evidence | Permitted claim | Additional obligation |
|---|---|---|
| A route resolves in a pinned packet | This occurrence is present | Establish its role and type |
| A term mentions a hypothesis | This term references it | Show what fails when the hypothesis is removed |
| An arithmetic identity holds | These expressions agree in the modeled algebra | Recover order, strictness, scope and all side conditions |
| An explanation proves the goal | This is a sufficient argument | Prove its correspondence to the supplied proof before attributing it |
| A sentence links to a theorem | A correspondence is proposed | Compare quantifiers, domains, assumptions and conclusion |
| A reader follows an edge | Navigation succeeded | Measure unaided explanation and rejection of false interpretations |

Example of unused relevance. In context h : P and k : Q, the proof
`(fun _ : Q => h) k` references k before reduction. It reduces to h.
A graph path can be real even when the proof survives deletion of its premise.
For necessity of an assumption in the statement, a countermodel of the
remaining assumptions and negated conclusion is stronger than failure of a
particular proof script.

Example of vacuity. In plus_33177, two equalities give abc = 1 and
a²+b²+c²+2abc = 1, hence a²+b²+c² = −1 over the reals. The contradiction
proves any target. The reader correctly flags a missing contrary use here.
The converse is invalid. With f : False and n : ¬P, the expression
`n (False.elim f)` mentions n, yet f alone suffices. Distinguish an
inconsistency witness, a model of the premises and an unknown status.
See [strategy audit](strategy.md).

## 4. Contradiction and direct proof require different certificates

Let D be upper minus lower. For a strict goal D > 0, the opposite assumption
is D ≤ 0. Suppose the diagram displays WD = R and W > 0. Given only R ≥ 0,
division yields D ≥ 0. The valuation W = 1, D = R = 0 refutes the stronger
inference. For a direct proof one needs R > 0, or separate exclusion of
equality, and the supporting evidence must be valid without the opposite
assumption. The original contradiction can remain perfectly valid.

I instrumented the in-memory arithmetic audit to retain plan.strict.
Two factored strict goals with multiplier witnesses, 51518 and 33763,
reach the reader text in proof-flow.js around line 351, which always ends
at ≥ 0. Both certificates contain a strict support term. In 51518 the
reconstructed sign trees do not themselves give a strict support. In 33763
one does. The original terms are accessible. The concluding text still
omits the step. The audit checks the strict flag on input, then omits it
from the plan sent to the Python scorer. Its direct metric therefore
measures coefficient recovery with links. It cannot certify a stand-alone
direct proof of every strict conclusion.

There is a second scope issue. A proof of WD = R under Γ and ¬P cannot
simply be displayed as a theorem of Γ. Check any dependencies introduced
by definitions, casts, equality transport and intermediate lemmas. A sound
route is to replay the proposed direct proof in Γ with ¬P removed.

## 5. Faithful extraction and useful invention

In proof 30699 the search produced a square whose coefficient is 3641.
The [identity](normalization.md) is checkable. It is not evidence that the
original prover selected that square. Many decompositions of a polynomial
are possible. A valid alternative is valuable if labelled as reconstruction.

The program requires separate identification of computed objects. Currently
a derived square carries a route to an original factor and a derived flag.
The reader suppresses a misleading hyperlink for that square. Its record
still lacks a separate checked derivation identifier. A verifier should be
able to distinguish an origin, a list of input witnesses and a computed
derivation even without the UI.

Cyclic symmetry admits several distinct tests. Invariance of a multiplier
under rotation does not entail invariance of the goal, the assumptions, the
proof term or the argument. For example x+y+z is invariant while x > y
changes to y > z. State exactly which object the rotation acts on.

## 6. What the experiments permit

The seventh selection contained 24 compiled proofs and one repeated
projected type. The previous and new methods both passed the direct
coefficient criterion on 23/23 distinct cases. This provides no new
evidence of an incremental gain on hard cases. The three original failures
became development cases. The order of 88 million expanded occurrences
describes traversal size, not 88 million independent mathematical choices.

The defensible research question is whether a reader can reconstruct
sufficient reasons, identify the role of a selected inference, and reject
a plausible but invalid explanation. Compare article alone, article with
Lean, and article with Lean plus geometry. Include a wrong binder, lost
strictness, inconsistent premises, and a valid alternative attributed to
the wrong proof. Score false acceptance separately. Keep theorem families
together when splitting development and evaluation sets.

## 7. A minimal contract for geometric proof objects

For each diagram fragment record environment and edition, input context,
output judgment, local assumptions introduced and discharged, typed ports,
origin routes, relation to the original, and verification state. The minimum
useful relations are occurrence, verified transformation, alternative proof,
editorial explanation and unknown. One fragment can have several relations.

For each claimed inference, require a witness in its stated context. When
composing fragments, substitute outputs into inputs with capture avoidance
and check their types. When folding, expose the undischarged assumptions at
the boundary. When presenting a new proof of P, check it in the intended
environment and compare the permitted axiom set. Equality to the old proof
by proof irrelevance is insufficient evidence of explanatory fidelity.

The strongest immediate test is adversarial round trip. Export a small
theorem, mutate a diagram in a way that changes its mathematical meaning,
then require the verifier to reject it or explicitly downgrade the claim.
Include changes that preserve the final proposition while changing the
inference being asserted. The existing two parser counterexamples should
be regression fixtures.

Gödel's second incompleteness theorem concerns internal consistency proofs
under specific hypotheses. It is not an objection to checking individual
finite witnesses. The relevant discipline here is to expose the metatheory
and trust assumptions behind each claim. See the [Stanford Encyclopedia of
Philosophy](https://plato.stanford.edu/entries/goedel-incompleteness/).

# From `11-astra-ltu`

Collected 2026-11-27. See the note in README.md on what is reliable here.

### 65. Four ways to break confluence and four kinds of universe

The paper modifies interaction nets in four ways, including competing rules and multiple principal ports. Turn those into four experimental universes in which the source of choice differs.

> INs are a refinement of graph rewriting which keeps only the essential features in the system.

[Non-Deterministic Interaction Nets · Andris Birkmanis, 2005-01-06](http://lambda-the-ultimate.org/node/465) · [Archived thread](https://web.archive.org/web/20220522012849/http://lambda-the-ultimate.org/node/465)

The exchange distinguishes mutual encodability from a formalism feeling natural. Compilers tend to erase the distinction in an expressivity theorem, although the locality, branching cost and causal record of a simulation can be wildly different. Ember's existing interaction combinators remove the cost of building a graph machine before the interesting comparative experiment can begin.

Implement all four calculi side by side in obend. Put the same negotiation or rendezvous game into each. Exhaustively compare possible observation traces on bounded nets, then measure causal depth, forced synchronizations and graph growth of cross-encodings on the GPU. A missing or extra play is a concrete refutation. It would give distributed-world designers a choice of primitives grounded in what their worlds can afford to do.

<a id="find-66"></a>

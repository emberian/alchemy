# From `03-astra-lists`

Collected 2026-11-27. See the note in README.md on what is reliable here.

### 52. Specialize an interpreter by letting its pieces collide

“An interpreter is a program that obeys passive data.” On 2011-10-29 Johnicholas proposed bringing Hartmann, Jones, and Simonsen’s self-interpreter into Organic Builder. Their blob language had a self-interpreter. The game had binary interactions and a constructor demonstration, and Hutton explained that it lacked a way for players to supply their own arrangements. How much of a language implementation can be manufactured inside the same symbolic world as the language? [Johnicholas’s reply](https://groups.google.com/g/organicbuilder/c/mrU5NdMPcyY/m/W0YRciRstDQJ) · [Hutton’s response](https://groups.google.com/g/organicbuilder/c/mrU5NdMPcyY/m/FCQu9yNRnQ8J)

Build a game whose pieces encode a program, its input, an interpreter, and a partial evaluator as ordinary trees of colored symbols. Realize the Futamura projections as constructions in the game. Specializing the interpreter on a program produces a new population of pieces that runs that program on fresh data. Then specialize the specializer. obend supplies an external evaluator and HOL4 can check a simulation relation for terminating programs under specified collision scheduling. Count collisions, transient pieces, and substrate steps saved against interpretation on held-out inputs. A successful projection would give programming-language semantics an experimentally observable cost in a universe with its own laws of motion.

<a id="find-53"></a>

---

### 69. A lambda reactor that has to pay for forgetting

“Chemistry is already a functional language, so I'm not so sure that there's any more baked in than what chemical reaction rules give you.” The following day a respondent identified a particular gift Fontana’s artificial chemistry gives its inhabitants. Applying one lambda term to another can discard the history that would let the product fall apart again. This was a disagreement about what a computational experiment had silently assumed. [Wesley Smith, FONC, 2011-09-20, article 2565](nntp://news.gmane.io/gmane.comp.lang.smalltalk.fonc/2565) · [Reply, 2011-09-21, article 2566](nntp://news.gmane.io/gmane.comp.lang.smalltalk.fonc/2566) · [Thread index mirror](https://fonc.vpri.narkive.com/wXZ6xMKK/making-matter-come-alive)

Use obend interaction nets to run two universes of terms. One admits ordinary irreversible application. In the other, local rewrites retain or explicitly export enough information for an inverse, consuming a limited supply of clean storage. Give neither a host instruction to reproduce or a fitness reward. Search for self-maintaining families of expressions as storage and information exchange vary. A small checker must undo recorded microscopic histories exactly, balance the resource account and reproduce the statistical comparison against random rewrites with the same budget. Then isolate a family, delete its most frequent term, and measure which organization regenerates across fresh seeds. Even failure could locate the step where an artificial world had been borrowing its apparent organization from the evaluator.

<a id="find-70"></a>

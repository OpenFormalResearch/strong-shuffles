# Strong shuffles by independent lazy transpositions

**OpenFormalResearch** · Unsigned research draft · 1 January 2027

[Read the paper (PDF)](paper.pdf) · [TeX source](paper/main.tex) · [Formal scope](FORMAL_SCOPE.md) · [Reproduce the checks](REPRODUCING.md)

> **AI disclosure.** ChatGPT and Codex agents carried out the mathematical exploration, proof development, writing, Lean formalization and automated checks. The human organizer set the goals and coordinated the work. The draft awaits independent human review. [Contributions and limitations](AI_DISCLOSURE.md)

## The result

Fix $1\le k\le n$. One list of pairs of positions and swap probabilities must work for **every** ordered input of $k$ distinct labels. Each gate uses an independent coin. Every ordered tuple of distinct output positions must have probability $1/(n)_k$, where $(n)_k=n(n-1)\cdots(n-k+1)$.

The paper addresses [Questions 4.2 and 4.3 of Janzer, Johnson and Leader](https://arxiv.org/pdf/2210.13286v1#page=14).

- For each fixed $k$, the length is at most $O_k(n(\log(2n))^{1+2\lfloor\log_2 k\rfloor})$. Complementary swap probabilities and centred moments let the construction use lower-order shuffles within four quarter blocks.
- For pairs the minimum length is $\Theta(n\log n)$. A rectangular construction gives the upper bound. The lower bound follows from the one-label bound of Janzer, Johnson and Leader.

The results count gates with real probabilities. They do not bound the cost of generating those coins, determine the best leading constant or improve the bound for shuffling all labels.

## What to check first

1. Compare the order of the quantifiers in [the network definition](lean/K6Program.lean) with [Question 4.2](lean/ExactQuestion.lean). The list is fixed before the inputs are chosen.
2. Check the dependence between the two halves in Proposition 3.2. Within a half, centring addresses the joint moments needed inside each quarter.
3. In Proposition 6.1 check where a whole batch of columns is averaged. See [the grid step](lean/JZGrid.lean), [pair bounds](lean/JZEnd.lean), [list equivalence](lean/JZLists.lean) and [the statement map](FORMAL_SCOPE.md).

## Reproduction

Read [the prerequisites](REPRODUCING.md) before running code. From a clean checkout, check the source inventory with `sh lean/verify.sh --check-inputs`. With the matching Lean toolchain and prebuilt libraries, `sh lean/verify.sh` builds the project in a fresh directory, checks axiom use and replays the declarations. Run `sh build-paper.sh` separately with the cached TeX bundle.

The reference run covers 108 project modules and 1,549 declarations, with zero omissions in replay. Inspect [the theorem types](lean/expected/endpoints.txt), [axiom report](lean/expected/axioms.tsv) and [replay report](lean/expected/replay.tsv). These checks concern the encoded propositions. Assessing the correspondence with the paper and the scope of prior work requires separate review.

## Feedback and reuse

Corrections, independent checks and pointers to earlier work are welcome through this repository's **Issues** tab. For a mathematical objection, include the theorem, the step in question and a proposed counterexample or reference when possible. For a reproduction problem, include the tool versions and a short redacted error message. Keep personal details, credentials and private logs out of public issues.

OpenFormalResearch identifies the project. This unsigned draft has not undergone human peer review. The literature review may be incomplete. See [rights and third-party notices](RIGHTS.md) before reuse.

# Mapping the two questions to the formal statements

Read [the endpoint commands](lean/Verify/Endpoints.lean) together with [the recorded output](lean/expected/endpoints.txt). Names below are relative to the namespace `JJLk`. The root is [JZLists](lean/JZLists.lean). The complete project closure was rebuilt, including the 65 earlier project modules for Question 4.2.

## Model and quantifiers

A [network](lean/K6Program.lean) has a finite gate type, a list enumerating it exactly once, fixed distinct endpoints for each gate, and fixed probabilities in [0,1]. The sample space is equivalent to the set of full bit assignments with the product law. Each assignment acts by a left fold in the stated order. All labels see the same bits. The gate list precedes the universal quantifiers over input and output injections. Repeated position pairs are allowed, with a separate bit on each occurrence.

The [test-function property](lean/K6Core.lean) compares expectations with those for a uniform permutation on tuples of size at most k. Repeated coordinates in a test are redundant because they factor through the distinct inputs. Testing the indicators of exact outputs suffices on finite spaces. The [minimum](lean/K0Min.lean) uses a default for an empty feasible set, and `U_spec` proves feasibility at the minimum for positive sizes. For pairs, the [list equivalence](lean/JZLists.lean) also gives the reverse implication for every length bound. No general-purpose Lean equivalence between all possible conventions for arbitrary k is claimed.

## What is proved

| Manuscript | Lean entry | Statement and dependency |
|---|---|---|
| Theorem 1.1 | [C0.direct_bits](lean/K0Main.lean) | For all k,n at least 1 there is one network of length at most 3 n floor(log₂ n)^(2 floor(log₂ k)+1) with the correct laws up to order k. This gives the displayed fixed-order bound. |
| Question 4.2 | [C0.question_four_two](lean/ExactQuestion.lean) | For each k at least 1 and each positive ε,δ, all sufficiently large n have one list of length at most δ n^(1+ε) giving probability 1/(n)ₖ for every pair of k-injections. The proof chooses a threshold at least k. |
| Lemma 5.1 | [Pair.matching](lean/JMMatching.lean) | A dyadic one-point shuffle mixes every prescribed matching edge. Linearity handles weights. |
| Proposition 6.1 | [Pair.pair_grid](lean/JZGrid.lean) | Unconditional proof of GridStep 6 using [preparation](lean/JZFront.lean), [the final batch construction](lean/JZBack.lean), [finite fields](lean/JFAffine.lean) and the [gate count](lean/JNBounds.lean). |
| Theorem 1.2, upper bound | [Pair.pair_cost and Pair.question_four_three](lean/JZEnd.lean) | For n at least 2 one list of length at most 6498 n floor(log₂ n) works for all ordered pairs. The grid premise of the [intermediate rate lemma](lean/JRRate.lean) is discharged. |
| Theorem 1.2, lower bound | [Pair.pair_lower](lean/JLLower.lean) | The known one-label bound gives n ln n ≤ 2 U₂(n) ln 2. See also the [reference trajectories](lean/JLPath.lean). |
| Question 4.3 | [Pair.question_four_three_theta](lean/JZEnd.lean), [Pair.list_pair_iff](lean/JZLists.lean) | A two-sided Θ statement at infinity for the minimum and an equivalence to the raw list formulation for n at least 2. |

## Limits of the comparison

The paper and Lean prove the same main asymptotic claims. Intermediate constants can differ. For example the dyadic induction in the paper can use 361, whereas the general rate lemma in Lean uses 1083 when the grid constant is 6. Nothing here asserts the best constant. The alternative argument in the final remark, the optional deletion of deterministic gates, publication history and the informal text are outside this verification. The proofs are existence proofs with real probabilities. The package does not verify generation of biased coins, rational encodings, sharp bounds for orders three and four, or an improved full-permutation bound.

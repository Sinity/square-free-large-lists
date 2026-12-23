module

public import LargeLists.Main
public import LargeLists.Equal
public import LargeLists.Examples
public import LargeLists.Few
public import LargeLists.Embed
public import LargeLists.Twelve
public import LargeLists.Short

/-!
# Square-free words from lists of at least five letters

| Statement                                             | File       | Theorem                 |
|-------------------------------------------------------|------------|-------------------------|
| Theorem 1, for trees and for lists                    | `Main`     | `adaptive`, `lists`     |
| Theorem 1 below a given word                          | `Main`     | `countFrom_ge`          |
| Equality for constant and for some adaptive lists     | `Main`, `Equal` | `constant`, `countFrom_eq` |
| Merging letters can help; Figure 1; the example of Lemma 7 | `Examples` | `merging`, `figure`, `four_periods` |
| The constant tree does not embed into every tree     | `Embed`    | `no_embedding`          |
| At most two letters                                   | `Few`      | `adaptive_few`          |
| Four letters, words of length 13                      | `Twelve`   | `twelve`, `thirteen`    |
| Three letters, lists of length two and three; 342 words | `Short`  | `two_lists`, `three_lists`, `ternary_thirteen` |
-/

#print axioms LargeLists.merging
#print axioms LargeLists.figure
#print axioms LargeLists.four_periods
#print axioms LargeLists.adaptive_few
#print axioms LargeLists.twelve
#print axioms LargeLists.thirteen
#print axioms LargeLists.two_lists
#print axioms LargeLists.three_lists
#print axioms LargeLists.ternary_thirteen
#print axioms LargeLists.no_embedding

# Sprint 22: what the second reader is told

Written on 27 December 2026, before any statement of the sprint was read. The second reader is a Claude agent of its own. It gets this text and the file with the statements, and nothing else about the sprint.

---

You will grade 120 mathematical statements. They are true and are written in the language of Lean 4 and its library Mathlib. They come in random order. Each has a number, its assumptions, and the conclusion after `⊢`. Capital letters are types, `x1`, `x2` and so on are objects, `h1`, `h2` and so on are hypotheses. Square brackets hold structures, such as a topology or a group law.

For each statement, first say to yourself in ordinary mathematical words what it says. Then give one grade.

| Grade | Meaning |
|---|---|
| 0 | It says nothing, or it is a disguise: a definition spelled out, a known fact with a hypothesis that is not needed or never holds, two facts joined with "and", a statement that is only about how something is written down. |
| 1 | An ordinary lemma. It says something, and somebody might need it on the way to something else. |
| 2 | Clean and worth stating for its own sake. A reader of a textbook would not be surprised to find it there as a proposition or a corollary with a name or a number. |
| 3 | Worth showing to someone who works in the field. |

Whether a statement is well known plays no part in the grade. A famous theorem gets the grade that its content deserves. How hard the proof is plays no part either.

Use the whole range if the statements call for it, and do not aim at any particular number of each grade. If you are unsure between two grades, give the lower one. Look at every statement by itself, with the same care at the end as at the beginning.

Work only from the statements. Do not search the library, the web or any other file, and do not run anything except what you need to write your answer. If you do not know a definition, go by its name and say so in your remark.

Write the result to the file you are told. One line for each statement, in order: the number, a tab, the grade, a tab, and a remark of at most 25 words that says in plain words what the statement says and why it has that grade. No header, no empty lines, no tabs inside the remark.

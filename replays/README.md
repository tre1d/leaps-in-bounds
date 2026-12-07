# Replay the upper bound R(B₆,B₁₁) ≤ 35

Use the checkout's pinned Lean 4.36.0 and Mathlib with Elan on PATH. From the repository root, run:

```sh
(cd formal && lake exe cache get)
python -B replays/check-book-ramsey-6-11.py
```

The script builds the upper bound and runs Leaps in Bounds' kernel checker. The positive entry is `LeapsInBounds.BookRamsey.UpperBound 6 11 35`. The checker compares it to the expanded theorem, replays the proof through the Lean kernel and checks its axioms. Expect one JSON entry reporting a statement mismatch for the intentionally false bound 34 and a success message from the replay script.

The proof counts degree deficits in an avoiding coloring and enumerates its 1,568 possible degree profiles. Incidence constraints, integer certificates and spectral inequalities eliminate all but the regular profile. In the regular case, cyclotomic norm and trace identities force the trace to be divisible by 6, while the deficit matrix identities give −104.

Codex developed and formalized this upper bound in the Record Hunting project. The existing lower bound comes from kimu3-slime's accepted 34-vertex witness. [Lower-bound certificate](https://github.com/daniel-munro/leaps-in-bounds/blob/65e1eace6c60a484e6a22af7da2453bdb814680b/certificates/book-ramsey/book-ramsey-6-11-lower-35.yml)

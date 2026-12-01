# Pythagorean theorem

In a right triangle, the square on the hypotenuse equals the sum of the squares on the other two sides.

**Source:** Wikipedia, "Pythagorean theorem"; Freek Wiedijk, *Formalizing 100 Theorems*, item 4.
**Status:** verified, Tier 0. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

## What is checked

`Theorems/PythagoreanTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Did not cite Mathlib's dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two. Right angle gives inner product zero, then expand the squared norm of (A-C)-(B-C).

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

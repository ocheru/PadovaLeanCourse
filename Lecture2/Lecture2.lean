module

import Mathlib.Basic.Real.Basic

public section
set_option linter.unusedTactic false

/-!
# 0. Functions
-/

/-
This function takes a natural number n and returns n + n.
The parentheses in `(n : ℕ)` declare an input and its type.
-/
def twice (n : ℕ) : ℕ := n + n

#check twice
#check twice 3
#eval twice 3


/-
We can instead give the function's type first and use `fun` to describe its value.
`fun n => n + n` means the function n ↦ n + n.
-/
def twice' : ℕ → ℕ := fun n ↦ n + n

/-
Function application is written with a space: `twice 3`.
`twice (3)` is also valid, but the parentheses are unnecessary.

For a compound input, parentheses matter:
* `twice (3 + 1)` doubles 3 + 1.
* `twice 3 + 1` means `(twice 3) + 1`.
-/
#eval twice' (3)
#eval twice (3 + 1)
#eval twice 3 + 1   --(twice 3) + 1

#eval twice' 3 + 1

/-
For nested applications, write `twice (twice 3)`.
The inner call produces the number passed to the outer call.
`twice twice 3` would try to give a function to twice, which expects a number.
-/
#eval twice (twice 3)
#check twice (twice 3)


/-
A function can take several inputs. `(m n : ℕ)` abbreviates `(m : ℕ) (n : ℕ)`.
The type ℕ → ℕ → ℕ is read as ℕ → (ℕ → ℕ).
-/
def add (m n : ℕ) : ℕ := m + n
-- add : ℕ → (ℕ → ℕ)
--      3 ↦ (3 + _) : 4 ↦ 3 + 4
--
#check add
#check add 3
#eval add 3 4
#eval (add 3) 4
#eval add (twice 3) (3 + 1)

/-
`add 3` is itself a function, waiting for the second input.
So `add 3 4` means `(add 3) 4`.

`add (3, 4)` would supply a single pair; it does not fit the type of add.
Parentheses group an expression. A comma makes a pair.
-/

--def add' : ℕ × ℕ → ℕ := fun ⟨x,y⟩ => x + y



/-
F1. A function of one number. Do not use `fun`.

Define `squarePlusOne`, which takes n and returns the square of n, plus 1.
Evaluate it at 0 and at 3.
Then compare its value at 3 + 1 with its value at 3, plus 1.
-/

-- Write the definition and evaluations here (F1).
def squarePlusOne (n : ℕ) : ℕ := n ^ 2 + 1

#eval squarePlusOne (3 + 1)
#eval squarePlusOne 3 + 1

/-
F2. Two inputs and a partial application. Use `fun`.

Define `weightedSum`: given a and b, return a² + 2b.
Give the function's type first, then use `fun` for its two inputs.
Evaluate it with a = 2, b = 3, and with a = 3, b = 2.
Fix its first input to 2 and call the resulting function `atTwo`.
Evaluate `atTwo` at 4.
-/

-- Write the definitions and evaluations here (F2).
def weightedSum : ℕ → ℕ → ℕ := fun a b => a ^ 2 + 2 * b
#eval weightedSum 2 3
#eval weightedSum 3 2

def atTwo := fun b => weightedSum 2 b
-- also weightedSum 2

#check atTwo
#eval atTwo 4

/-!
# 1. `intro` and `exact`
-/

/-
P is a proposition, and h is a proof of P.
The goal is displayed after ⊢ in the Infoview.
`exact h` gives Lean a proof of the goal.
-/
example {P : Prop} (h : P) : P := by
  exact h


/-
A proof of P → Q takes a proof of P and returns a proof of Q.
We give h to hpq by writing `hpq h`.
-/
example {P Q : Prop} (h : P) (hpq : P → Q) : Q := by
  --#check hpq h
  exact hpq h

/-
In `{P Q : Prop}`, the braces make P and Q implicit parameters:
Lean can infer them from the types of the proofs we supply.
-/


/-
To prove an implication, assume its premise.
`intro h` introduces a hypothesis h : P; the remaining goal is R.
-/
example {P Q R : Prop} (hpq : P → Q) (hqr : Q → R) : P → R := by
  intro h
  --#check hpq h
  exact hqr (hpq h)

/-
The same function application syntax works for numbers and proofs.
In `hqr (hpq h)`, the inner call produces the proof passed to the outer call.
-/


/-!
## Introducing an arbitrary input
-/

/-
To prove a statement beginning with ∀ x, use `intro x`.
We can supply a number and then a proof about it to a hypothesis.
Here `hsq x` proves 0 ≤ x * x, and hf takes that proof as its second input.
-/
example (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)   -- hf : (t : ℝ) → (0 ≤ t) → (0 ≤ f t)
    (hsq : ∀ t : ℝ, 0 ≤ t * t) :      -- hsq : (t : ℝ) → (0 ≤ t * t)
    ∀ x : ℝ, 0 ≤ f (x * x) := by      -- goal : (x : ℝ) → (0 ≤ f (x * x))
  intro x
  --#check hf (x * x) (hsq x)
  exact hf (x * x) (hsq x)
  -- hf : (t : ℝ) → (0 ≤ t) → (0 ≤ f t)
  --       x * x ↦ a proof that 0 ≤ x * x ↦ proof of 0 ≤ f (x * x)



/- `intro x hx` introduces x and then the assumption hx in one line. -/


/-!
## Exercises 1–5
-/

/- Exercise 1. Chain three implications, using `intro` and `exact`. -/
example {P Q R S : Prop}
    (hpq : P → Q) (hqr : Q → R) (hrs : R → S) : P → S := by
  intro hp
  exact hrs (hqr (hpq hp))


/- Exercise 2. Supply the two assumptions in the order expected by h. -/
example {P Q R : Prop} (h : P → Q → R) : Q → P → R := by
  intro hq hp
  exact h hp hq


/- Exercise 3. Use a rule with two numerical inputs and two proof inputs. -/
example (F : ℝ → ℝ → ℝ)
    (hF : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ F a b) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ F x x := by
  intro x hx
  exact hF x x hx hx


/- Exercise 4. Apply a function preserving nonnegativity twice. -/
example (f : ℝ → ℝ) (hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f (f x) := by
  sorry

/-
Exercise 5. Write the statement and the proof.

Let f, g : ℝ → ℝ each send nonnegative numbers to nonnegative numbers.
Prove that g(f(x)) is nonnegative whenever x is nonnegative.

Use `theorem nonnegative_composition ... : ... := by` to name your result.
Write both function properties and the conclusion using ∀ and →.
-/

-- Write your theorem here (exercise 5).




/-!
# 2. `apply` and `specialize`
-/

/-
We have hpq : P → Q and want to prove Q.
`apply hpq` changes the goal to P.
-/
example {P Q : Prop} (h : P) (hpq : P → Q) : Q := by
  apply hpq
  exact h


/-
We can also work with the hypothesis instead of the goal.
`specialize hpq h` replaces hpq : P → Q with hpq : Q.
Watch its type change in the Infoview.
-/
example {P Q : Prop} (h : P) (hpq : P → Q) : Q := by
  specialize hpq h
  exact hpq


/-
A rule with two premises gives two goals.
The bullet · starts the proof of one goal; indent the lines belonging to it.
-/
-- Watch both goals appear after `apply htrans`.
example (a b c : ℝ)
    (htrans : a ≤ b → b ≤ c → a ≤ c)
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply htrans
  · exact hab
  · exact hbc


/-
`specialize` also supplies inputs to a universally quantified hypothesis.
A compound input goes in parentheses, just as in any function application.
-/
example (f g : ℝ → ℝ) (M x : ℝ) (hf : ∀ t : ℝ, f t ≤ M) :
    f (g x) ≤ M := by
  specialize hf (g x)
  exact hf

/-
We can supply several inputs at once: `specialize hf a b hab`.
After specializing, hf is the resulting proof; its general version is gone.
`apply hf` uses the hypothesis without replacing it.
-/


/-!
## Exercises 6–10
-/

/- Exercise 6. Two consequences of P feed into a rule with two premises. -/
example {P Q R S : Prop}
    (hpq : P → Q) (hpr : P → R) (hqrs : Q → R → S) : P → S := by
  sorry


/- Exercise 7. A longer inequality chain. Choose the middle point at each step. -/
example (a b c d : ℝ)
    (htrans : ∀ x y z : ℝ, x ≤ y → y ≤ z → x ≤ z)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : a ≤ d := by
  sorry


/- Exercise 8. Use a bound beyond N at the shifted index N + k. -/
example (u : ℕ → ℝ) (N : ℕ) (M : ℝ)
    (hu : ∀ n : ℕ, N ≤ n → u n ≤ M)
    (hshift : ∀ k : ℕ, N ≤ N + k) :
    ∀ k : ℕ, u (N + k) ≤ M := by
  sorry


/- Exercise 9. Two order reversals preserve order. -/
example (f : ℝ → ℝ)
    (hf : ∀ a b : ℝ, a ≤ b → f b ≤ f a) :
    ∀ x y : ℝ, x ≤ y → f (f x) ≤ f (f y) := by
  sorry


/-
Exercise 10. Write the statement and the proof.

Let f, g : ℝ → ℝ. Suppose f preserves inequalities and g reverses them.
Prove that the function x ↦ f(g(x)) reverses inequalities.

Name the result `increasing_after_decreasing` and spell out the properties with ∀ and →.
-/

-- Write your theorem here (exercise 10).






/-!
# 3. `rw`
-/

/-
Here hpq : P ↔ Q is a logical equivalence between propositions.
`rw [hpq]` replaces P with Q in the goal.
-/
example {P Q : Prop} (h : Q) (hpq : P ↔ Q) : P := by
  rw [hpq]
  exact h


/-
`rw [hpq] at h` rewrites inside the hypothesis h.
-/
example {P Q : Prop} (h : P) (hpq : P ↔ Q) : Q := by
  rw [hpq] at h
  exact h


/-
An equality can rewrite part of a larger expression.
When both sides become identical, `rw` finishes the equality automatically.
-/
example (a b : ℝ) (h : a = b) : a * a = b * b := by
  rw [h]


/-
Use ← to rewrite in the other direction.
Type `\l` followed by a space to get ←.
-/
example (x y : ℝ) (hxy : x = y) (hx : 0 ≤ x) : 0 ≤ y := by
  rw [← hxy]
  exact hx

/-
`rw [h₁, h₂]` performs two rewrites in order.
The first rewrite below changes the goal to b + 2 = c.
The second rewrite closes it.
To see the intermediate goal, write `rw [h₁]` and `rw [h₂]` on separate lines.
-/
example (a b c : ℝ) (h₁ : a + 1 = b) (h₂ : b + 2 = c) :
    (a + 1) + 2 = c := by
  rw [h₁, h₂]


/-
A universally quantified identity supplies an equality for each input.
Here `hu (g x)` is a proof of u (g x) = f (g x).
We give that equality to `rw`, then use `hfg x` for the next rewrite.
Both rewrites happen inside the larger expression with + 1.
-/
example (f g u : ℝ → ℝ) (x : ℝ)
    (hu : ∀ t : ℝ, u t = f t)
    (hfg : ∀ t : ℝ, f (g t) = g (f t)) :
    u (g x) + 1 = g (f x) + 1 := by
  rw [hu (g x), hfg x]


/-!
## Exercises 11–15
-/

/- Exercise 11. One rewrite inside a product. -/
example (a b : ℝ) (h : a + 2 = b) : (a + 2) * (a + 2) = b * b := by
  sorry


/- Exercise 12. Change the parentheses to make hab usable. -/
example (a b c d : ℝ)
    (hassoc : ∀ x y z : ℝ, (x + y) + z = x + (y + z))
    (hab : a + b = d) : a + (b + c) = d + c := by
  sorry


/- Exercise 13. Rewrite a hypothesis, then cancel a function. -/
example (f g : ℝ → ℝ)
    (hfg : ∀ x : ℝ, f (x + 2) = g x)
    (hg : ∀ a b : ℝ, g a = g b → a = b) :
    ∀ a b : ℝ, f (a + 2) = f (b + 2) → a = b := by
  sorry


/- Exercise 14. An involution is injective. -/
example (f : ℝ → ℝ) (hf : ∀ x : ℝ, f (f x) = x) :
    ∀ x y : ℝ, f x = f y → x = y := by
  sorry


/-
Exercise 15. Write the statement and the proof, using all five tactics.

Let f, g, u : ℝ → ℝ. Suppose f and g are increasing, and u(x) = g(f(x)) for every x.
Prove that u is increasing. Here increasing allows equality.

Name the result `increasing_of_composition`.
Write the function properties with ∀ and →, including the conclusion.
-/

-- Write your theorem here (exercise 15).






/-!
# Bonus exercises
-/

/- Bonus 1. The input needed by h is itself a proof of an implication. -/
example {P Q R S : Prop}
    (h : (P → R) → S) (hpq : P → Q) (hqr : Q → R) : S := by

  sorry


/- Bonus 2. Cancel a scale factor and a translation, in the right order. -/
example
    (hscale : ∀ a b : ℝ, 3 * a = 3 * b → a = b)
    (hshift : ∀ a b : ℝ, a + 2 = b + 2 → a = b) :
    ∀ a b : ℝ, 3 * (a + 2) = 3 * (b + 2) → a = b := by
  sorry


/- Bonus 3. Bound an expression using two uniform bounds. -/
example (f g u : ℝ → ℝ) (A B : ℝ)
    (hf : ∀ x : ℝ, f x ≤ A) (hg : ∀ x : ℝ, g x ≤ B)
    (hadd : ∀ a b c d : ℝ, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hu : ∀ x : ℝ, u x = f (g x) + g (f x)) :
    ∀ x : ℝ, u x ≤ A + B := by
  sorry


/- Bonus 4. If f is an involution and commutes with g, simplify f(g(f(x))). -/
example (f g : ℝ → ℝ)
    (hf : ∀ x : ℝ, f (f x) = x)
    (hcomm : ∀ x : ℝ, f (g x) = g (f x)) :
    ∀ x : ℝ, f (g (f x)) = g x := by
  sorry


/- Bonus 5. An increasing function between two order reversals. Use all five tactics. -/
example (f g u : ℝ → ℝ)
    (hf : ∀ a b : ℝ, a ≤ b → f a ≤ f b)
    (hg : ∀ a b : ℝ, a ≤ b → g b ≤ g a)
    (hu : ∀ x : ℝ, u x = g (f (g x))) :
    ∀ x y : ℝ, x ≤ y → u x ≤ u y := by
  sorry


/- Bonus 6. Recover order through a function that reflects inequalities. -/
example (f g : ℝ → ℝ)
    (hreflect : ∀ a b : ℝ, f a ≤ f b → a ≤ b)
    (hfg : ∀ x : ℝ, f (g x) = x) :
    ∀ x y : ℝ, x ≤ y → g x ≤ g y := by
  sorry


/- Bonus 7. Recover a uniform bound after reparametrizing and translating. -/
example (f g p : ℝ → ℝ) (M B : ℝ)
    (hf : ∀ t : ℝ, f t ≤ M)
    (hg : ∀ x : ℝ, g x + 3 = f (p x))
    (hM : M = B + 3)
    (hcancel : ∀ a b : ℝ, a + 3 ≤ b + 3 → a ≤ b) :
    ∀ x : ℝ, g x ≤ B := by
  sorry


/-
Bonus 8. Bound the distance between two functions by going through a third.
Here |t| denotes the absolute value of t. Choose the middle point in the triangle inequality.
-/
example (f g k : ℝ → ℝ) (A B : ℝ)
    (hfg : ∀ x : ℝ, |f x - g x| ≤ A)
    (hgk : ∀ x : ℝ, |g x - k x| ≤ B)
    (htriangle : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c|)
    (hadd : ∀ a b c d : ℝ, a ≤ b → c ≤ d → a + c ≤ b + d)
    (htrans : ∀ a b c : ℝ, a ≤ b → b ≤ c → a ≤ c) :
    ∀ x : ℝ, |f x - k x| ≤ A + B := by
  sorry


/-
Bonus 9. Two commuting idempotent functions have an idempotent composition.
A function p is idempotent when p(p(x)) = p(x).
-/
example (p q u : ℝ → ℝ)
    (hp : ∀ x : ℝ, p (p x) = p x)
    (hq : ∀ x : ℝ, q (q x) = q x)
    (hcomm : ∀ x : ℝ, p (q x) = q (p x))
    (hu : ∀ x : ℝ, u x = p (q x)) :
    ∀ x : ℝ, u (u x) = u x := by
  sorry


/-
Bonus 10. Transfer injectivity through a change of variables.
The identity p(f(x)) = g(p(x)) tells you how to move between the two descriptions.
-/
example (f g p : ℝ → ℝ)
    (hp : ∀ a b : ℝ, p a = p b → a = b)
    (hg : ∀ a b : ℝ, g a = g b → a = b)
    (hintertwine : ∀ x : ℝ, p (f x) = g (p x)) :
    ∀ a b : ℝ, f a = f b → a = b := by
  sorry


/-
Bonus 11. If h commutes with f, it also commutes with the inverse of f.
You may need to insert an inverse identity by rewriting backwards.
-/
example (f g h : ℝ → ℝ)
    (hleft : ∀ x : ℝ, g (f x) = x)
    (hright : ∀ x : ℝ, f (g x) = x)
    (hcomm : ∀ x : ℝ, f (h x) = h (f x)) :
    ∀ x : ℝ, g (h x) = h (g x) := by
  sorry


/-
Bonus 12. Bound a longer composition when g(x) ≤ x.
Use the commutation identity to put both sides under the increasing function f.
-/
example (f g u : ℝ → ℝ)
    (hf : ∀ a b : ℝ, a ≤ b → f a ≤ f b)
    (hg : ∀ x : ℝ, g x ≤ x)
    (hcomm : ∀ x : ℝ, f (g x) = g (f x))
    (hu : ∀ x : ℝ, u x = g (f (g x))) :
    ∀ x : ℝ, u x ≤ g (f x) := by
  sorry


/-
Bonus 13. Write the statement and the proof: an involution in new coordinates.

Let p, q, r, u : ℝ → ℝ. Suppose, for every x,
  p(q(x)) = x,    q(p(x)) = x,
  r(r(x)) = x,    u(x) = q(r(p(x))).
Prove that u(u(x)) = x for every x.

Name the result `involution_in_new_coordinates`.
Write each function identity as a universally quantified hypothesis.
-/

-- Write your theorem here (bonus 13).


/-
Bonus 14. Write the statement and the proof: transfer a period.

Let f, g, u : ℝ → ℝ and T : ℝ. Suppose, for every x,
  f(x + T) = f(x),    g(x + T) = g(x) + T,
  u(x) = f(g(x)).
Prove that u(x + T) = u(x) for every x.

Name the result `period_of_composition`.
State all three identities as hypotheses; no arithmetic lemmas are needed.
-/

-- Write your theorem here (bonus 14).


/-
Bonus 15. Write the statement and the proof: compose two distance estimates.
Use all five tactics.

Let f, g, u : ℝ → ℝ and L, M : ℝ, with 0 ≤ L. Suppose that
  |f(a) - f(b)| ≤ L * |a - b|,
  |g(a) - g(b)| ≤ M * |a - b|
for all a, b, and that u(x) = f(g(x)) for every x.
Prove that |u(x) - u(y)| ≤ L * (M * |x - y|) for all x, y.

Include these two order rules as hypotheses:
  htrans : ∀ a b c : ℝ, a ≤ b → b ≤ c → a ≤ c
  hmul : ∀ c a b : ℝ, 0 ≤ c → a ≤ b → c * a ≤ c * b

Name the result `difference_bound_of_composition`.
Keep the parentheses L * (M * |x - y|) in the conclusion.
-/

-- Write your theorem here (bonus 15).

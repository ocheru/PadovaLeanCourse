module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Tactic.Use

public section
set_option linter.unusedTactic false

namespace Lecture3

/-!
# 0. Products and projections
-/

/-
`ℕ × Bool` is a product type. An element is a pair whose first entry is a
natural number and whose second entry is a Boolean, either true or false.
The comma in (3, true) puts the two entries together.
-/
def samplePair : ℕ × Bool := (3, true)

#check samplePair

/-
The operations .1 and .2 are called projections. The first is also written
`Prod.fst` and the second `Prod.snd`. Check the type of each result.
-/
#check Prod.fst
#check Prod.snd
#check samplePair.1
#check samplePair.2
#eval Prod.fst samplePair
#eval Prod.snd samplePair

/- Read the entries and put them back together in the opposite order. -/
def swapPair (p : ℕ × Bool) : Bool × ℕ :=
  (p.2, p.1)

#eval swapPair samplePair

/-
A pair can have another pair as an entry. For p : ℕ × (Bool × ℕ), p.2 is a
pair of type Bool × ℕ, so p.2.1 is its first entry and has type Bool.
-/
example (p : ℕ × (Bool × ℕ)) : Bool :=
  p.2.1

/-
B1. Move the Boolean to the front and put the two numbers in a pair,
keeping their order. Use the projections of p.
-/
example (p : ℕ × (Bool × ℕ)) : Bool × (ℕ × ℕ) := by
  sorry

/-!
## From products to proofs
-/

/-
Angle brackets also build a pair when Lean knows the expected type.
Type `\<` and `\>` to enter ⟨ and ⟩.
-/
example : ℕ × Bool := ⟨3, true⟩

/-
The same brackets put two proofs together. Read P ∧ Q as “P and Q”.
Its proof contains a proof of P followed by a proof of Q.
-/
example {P Q : Prop} (hp : P) (hq : Q) : P ∧ Q :=
  ⟨hp, hq⟩

/- The projections work here too. From h : P ∧ Q, h.1 proves P and h.2 proves Q. -/
example {P Q : Prop} (h : P ∧ Q) : Q :=
  h.2

/-
The statement below says there is a number between 2 and 5, endpoints included.
A proof gives a number, called the witness, and a proof that it satisfies both
inequalities. With witness 3, `by decide` checks each numerical inequality.
-/
example : ∃ n : ℕ, 2 ≤ n ∧ n ≤ 5 :=
  ⟨3, ⟨by decide, by decide⟩⟩

/-
B2. Give the witness and both proofs in one term. Use `by decide` for each
numerical inequality.
-/
example : ∃ n : ℕ, 5 < n ∧ n < 8 := by
  sorry


/-!
# 1. `constructor` and `obtain`
-/

/-
To prove P ∧ Q, we need a proof of P and a proof of Q. After `constructor`,
the Infoview shows one goal for each proof in ⟨hp, hq⟩.
Each bullet focuses on one goal.
-/
example {P Q : Prop} (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq

/-
With h : P ∧ Q in the context, `obtain ⟨hp, hq⟩ := h` gives hp : P and hq : Q.
The brackets on the left say how to split h and name its two proofs.
-/
example {P Q : Prop} (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp

/-
On a goal P ↔ Q, `constructor` gives the two implications P → Q and Q → P.
A nested pattern such as ⟨hp, ⟨hq, hr⟩⟩ opens two conjunctions at once.
-/
example {P Q R : Prop} : (P ∧ (Q ∧ R)) ↔ ((P ∧ Q) ∧ R) := by
  constructor
  · intro h
    obtain ⟨hp, ⟨hq, hr⟩⟩ := h
    constructor
    · constructor
      · exact hp
      · exact hq
    · exact hr
  · intro h
    obtain ⟨⟨hp, hq⟩, hr⟩ := h
    constructor
    · exact hp
    · constructor
      · exact hq
      · exact hr

/-
We can also write the pair swap from the opening using tactics. Here
`obtain` names the number and the Boolean, and `constructor` asks for
the two entries of the new pair.
-/
example (p : ℕ × Bool) : Bool × ℕ := by
  obtain ⟨n, flag⟩ := p
  constructor
  · exact flag
  · exact n

/-!
## Exercises 1–5
-/

/- Exercise 1. Rearrange the three facts in a nested conjunction. -/
example {P Q R : Prop} (h : P ∧ (Q ∧ R)) : R ∧ (P ∧ Q) := by
  sorry

/- Exercise 2. Open the two rules, then use the same premise for both. -/
example {P Q R : Prop} (h : (P → Q) ∧ (P → R)) : P → Q ∧ R := by
  sorry

/-
Exercise 3. A point between a and b is also between c and d when
c ≤ a and b ≤ d. Use `Nat.le_trans` to chain each pair of inequalities.
-/
example (a b c d x : ℕ)
    (hlo : c ≤ a) (hhi : b ≤ d) (hx : a ≤ x ∧ x ≤ b) :
    c ≤ x ∧ x ≤ d := by
  sorry

#check Nat.le_trans

/- Exercise 4. In each direction, consider when you can assume P. -/
example {P Q R : Prop} : (P → Q ∧ R) ↔ ((P → Q) ∧ (P → R)) := by
  sorry

/-
Exercise 5. Write the statement and the proof.

Let a and x be natural numbers. Prove that x lies between a and a if and
only if x = a. Write “lies between” as a conjunction of inequalities.
Name the theorem `between_same_iff_eq`. Use `rw` and `Nat.le_antisymm`,
which turns a ≤ b and b ≤ a into a = b.
-/

#check Nat.le_antisymm

-- Write your theorem here (exercise 5).


/-!
# 2. `use` and existential witnesses
-/

/-
`use` supplies the witness in an existential goal. Here `use n + 1`
also closes the remaining equality n + 1 = n + 1 by reflexivity.
-/
example (n : ℕ) : ∃ k : ℕ, k = n + 1 := by
  use n + 1

/-
Here α is an arbitrary type, and P and Q are properties of elements of α.
After `use x`, the remaining goal is P x ∧ Q x.
-/
example {α : Type} {P Q : α → Prop} (x : α) (hp : P x) (hpq : P x → Q x) :
    ∃ y : α, P y ∧ Q y := by
  use x
  constructor
  · exact hp
  · exact hpq hp

/-
An existential hypothesis supplies a witness and a proof of its property.
`obtain ⟨x, hx⟩ := h` names both. Here we can reuse the same x.
-/
example {α : Type} {P Q : α → Prop} (h : ∃ x : α, P x ∧ Q x) :
    ∃ x : α, Q x := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨_, hq⟩ := hx
  use x

/-
The underscore skips a proof we do not need. In the example above, `use x`
also finds the proof `hq` in the context. The next example gives two witnesses
and leaves a conjunction to prove.
-/
example {α : Type} {P Q : α → Prop} (x y : α) (hp : P x) (hy : P y)
    (hpq : ∀ z : α, P z → Q z) :
    ∃ a b : α, Q a ∧ P b := by
  use y, x
  constructor
  · exact hpq y hy
  · exact hp

/-
With a hypothesis `h : ∃ x y : α, P x y`, the pattern ⟨x, ⟨y, hxy⟩⟩
opens both existential quantifiers at once. The proof hxy has type P x y.
-/

/-!
## Exercises 6–10
-/

/-
Exercise 6. Choose the next natural number. Use `Nat.lt_succ_self n` for
n < n + 1 and `Nat.le_refl` for the upper bound.
-/
example (n : ℕ) : ∃ k : ℕ, n < k ∧ k ≤ n + 1 := by
  sorry

#check Nat.lt_succ_self
#check Nat.le_refl

/- Exercise 7. Use one witness to prove two existence statements. -/
example {α : Type} {P Q : α → Prop} (h : ∃ x : α, P x ∧ Q x) :
    (∃ x : α, Q x) ∧ (∃ x : α, P x) := by
  sorry

/- Exercise 8. Compose two surjections. Start by finding a preimage under g. -/
example (f g : ℝ → ℝ)
    (hf : ∀ y : ℝ, ∃ x : ℝ, f x = y)
    (hg : ∀ z : ℝ, ∃ y : ℝ, g y = z) :
    ∀ z : ℝ, ∃ x : ℝ, g (f x) = z := by
  sorry

/-
Exercise 9. Give two endpoints for an interval that contains both m and n.
Try choosing m and n themselves.
-/
example (m n : ℕ) (hmn : m ≤ n) :
    ∃ a b : ℕ, (a ≤ m ∧ m ≤ b) ∧ (a ≤ n ∧ n ≤ b) := by
  sorry

/-
Exercise 10. Write the statement and the proof.

Let f : ℝ → ℝ and a, b : ℝ. Suppose f takes the value a somewhere and the
value b somewhere. Prove that there are x and y such that f x = a and f y = b.
State the two assumptions with ∃. Name the theorem `exists_pair_with_images`.
-/

-- Write your theorem here (exercise 10).


/-!
# 3. `have`
-/

/-
`have` names an intermediate fact. After the first `have` below, both hf and
hfx are in the context. We can use hf again with a different input.
-/
example (f : ℝ → ℝ) (hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f (f x) := by
  have hfx : 0 ≤ f x := hf x hx
  exact hf (f x) hfx

/-
With `have h : ... := by`, the indented block proves the intermediate goal.
After that block, the original goal is back, with h available in the context.
-/
example {P Q R S : Prop}
    (hpq : P → Q) (hpr : P → R) (h : (P → Q ∧ R) → S) : S := by
  have hboth : P → Q ∧ R := by
    intro hp
    constructor
    · exact hpq hp
    · exact hpr hp
  exact h hboth

/-
We can also name an equality that will serve as a rewrite rule.
Here `congrArg g hxy` applies g to the two sides of hxy.
-/
example (f g : ℝ → ℝ) (x y : ℝ) (hxy : f x = y) (hy : g y = 0) :
    g (f x) = 0 := by
  have hgxy : g (f x) = g y := congrArg g hxy
  rw [hgxy, hy]

#check congrArg

/-!
## Exercises 11–15
-/

/- Exercise 11. Use `have` for a ≤ c, then finish the chain. -/
example (a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    a ≤ d := by
  sorry

/-
Exercise 12. Name the two inequalities at x, then add them using
`add_le_add`.
-/
example (f g : ℝ → ℝ) (A B : ℝ)
    (hf : ∀ x : ℝ, f x ≤ A) (hg : ∀ x : ℝ, g x ≤ B) :
    ∀ x : ℝ, f x + g x ≤ A + B := by
  sorry

#check add_le_add

/-
Exercise 13. First prove a single rule `∀ x : α, P x → P (f x)` with `have`.
Then use this rule twice.
-/
example {α : Type} (f : α → α) (P Q : α → Prop)
    (hPQ : ∀ x : α, P x → Q x)
    (hQP : ∀ x : α, Q x → P (f x)) :
    ∀ x : α, P x → P (f (f x)) := by
  sorry

/-
Exercise 14. Find an intermediate value at each input. Name the inequalities
you need to show f x ≤ k x. Use `le_trans` to chain real inequalities.
-/
example (f g k : ℝ → ℝ)
    (h : ∀ x : ℝ, ∃ y : ℝ, f x ≤ y ∧ y ≤ g x)
    (hk : ∀ x : ℝ, g x ≤ k x) :
    ∀ x : ℝ, f x ≤ k x := by
  sorry

#check le_trans

/-
Exercise 15. Write the statement and the proof, using all four tactics.

Suppose the natural-number intervals [a, b] and [c, d] contain a common point.
Prove that there are endpoints lo ≤ hi such that every point between lo and hi
belongs to both original intervals. Try choosing equal endpoints, then name
the equality that identifies any point in your interval.

Name the theorem `exists_interval_inside_both`. Express membership in any
interval with two inequalities joined by ∧.
-/

-- Write your theorem here (exercise 15).


/-!
# Bonus exercises
-/

/-
Use the tactics from Lectures 2 and 3. The hints suggest intermediate
facts to prove with `have` and give the Mathlib lemmas you need.
Place the cursor on a `#check` line to see the lemma's type in the Infoview.
-/

/-!
## Mixed practice
-/

/--
Bonus 1. Translating an upper-bounded function preserves boundedness above.
If M is an upper bound for f, try M + c as the upper bound for g. At a fixed
x, name the bound for f x and rewrite using hg. From hx : f x ≤ M, the term
`add_le_add hx (le_refl c)` gives f x + c ≤ M + c.
-/
example (f g : ℝ → ℝ) (c : ℝ)
    (hf : ∃ M : ℝ, ∀ x : ℝ, f x ≤ M)
    (hg : ∀ x : ℝ, g x = f x + c) :
    ∃ B : ℝ, ∀ x : ℝ, g x ≤ B := by
  sorry

#check add_le_add
#check le_refl

/--
Bonus 2. If the composite g ∘ f is injective, then f is injective.
Start with f x = f y. Use `have` to name g (f x) = g (f y), proving it by
rewriting. The argument to an injectivity hypothesis is the equality of
outputs.
-/
example {α β γ : Type} (f : α → β) (g : β → γ)
    (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  sorry

/-- The ε–N definition of a sequence with limit L. Here |t| is the absolute value of t. -/
def HasLimit (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |u n - L| < ε

/--
Bonus 3. A constant sequence converges to its constant value.
Any cutoff works. Rewrite the error using `sub_self c`, which says
c - c = 0, and `abs_zero`, which says |0| = 0.
-/
example (c : ℝ) : HasLimit (fun _ : ℕ ↦ c) c := by
  sorry

#check sub_self
#check abs_zero

/--
Bonus 4. Under a surjection, a set has a point if and only if its preimage
has a point. In one direction, take the image of your witness. In the
other, specialize hf at a point of S, then choose its preimage and rewrite.
Here f x ∈ S says that x belongs to the preimage of S.
-/
example {α β : Type} (f : α → β) (S : Set β) (hf : Function.Surjective f) :
    (∃ x : α, f x ∈ S) ↔ (∃ y : β, y ∈ S) := by
  sorry

/--
Bonus 5. A left inverse and a right inverse of f agree. At an input y,
specialize the two identities so you can rewrite g (f (k y)).
-/
example {α β : Type} (f : α → β) (g k : β → α)
    (h : (∀ x : α, g (f x) = x) ∧ (∀ y : β, f (k y) = y)) :
    ∀ y : β, g y = k y := by
  sorry

/-!
## Longer proofs
-/

/--
Bonus 6. Two eventual bounds hold simultaneously after a common cutoff.
If the cutoffs are N and M, take max N M. For n beyond it, name the two
inequalities that let you specialize the original bounds at n.

`le_max_left N M` proves N ≤ max N M and `le_max_right N M` proves
M ≤ max N M. Use `Nat.le_trans` to chain natural-number inequalities.
-/
example (u v : ℕ → ℝ) (A B : ℝ)
    (hu : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u n ≤ A)
    (hv : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → B ≤ v n) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → u n ≤ A ∧ B ≤ v n := by
  sorry

#check le_max_left
#check le_max_right
#check Nat.le_trans

/-- The values of f lie between some lower and upper bounds. -/
def HasBounds (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x : ℝ, a ≤ f x ∧ f x ≤ b

/--
Bonus 7. A sum of bounded functions is bounded. Open the two bounds for each
function and choose bounds for w. At a fixed x, rewrite w x and combine the
two lower bounds, then the two upper bounds. If h₁ proves p ≤ q and h₂
proves r ≤ s, `add_le_add h₁ h₂` proves p + r ≤ q + s.
-/
example (f g w : ℝ → ℝ)
    (hf : HasBounds f) (hg : HasBounds g) (hw : ∀ x : ℝ, w x = f x + g x) :
    HasBounds w := by
  sorry

#check add_le_add

/--
Bonus 8. An injective function sends the intersection of two sets to the
intersection of their images.

Start with `apply Set.ext` to reduce set equality to an equivalence at each
point y. A proof of y ∈ f '' S contains a witness x, a proof of x ∈ S, and
an equality f x = y. Supply those three pieces in angle brackets to prove
membership in the image. Membership in an intersection gives a conjunction.
In the reverse direction, use `have` to name f x = f z for the two preimages
x and z. Then use injectivity to show x = z.
-/
example {α β : Type} (f : α → β) (hf : Function.Injective f) (S T : Set α) :
    f '' (S ∩ T) = (f '' S) ∩ (f '' T) := by
  sorry

#check Set.ext

/--
Bonus 9. Changing finitely many terms of a convergent sequence preserves its
limit. For a fixed ε, you have a cutoff from convergence and one from eventual
equality. Choose a cutoff where both apply. At an index n beyond it, name the
two inequalities N ≤ n and M ≤ n before rewriting the error of v.

For cutoffs N and M, `le_max_left N M` and `le_max_right N M` bound each
by max N M. `Nat.le_trans` lets you carry both bounds through to n.
-/
example (u v : ℕ → ℝ) (L : ℝ) (hu : HasLimit u L)
    (hagree : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → v n = u n) :
    HasLimit v L := by
  sorry

#check le_max_left
#check le_max_right
#check Nat.le_trans

/--
Bonus 10. Two closed intervals intersect exactly when each lower endpoint
is at most the other upper endpoint. In the reverse direction, try max a c.
Name a proof that it is at most b, and another that it is at most d.

Use `Nat.le_trans` to chain inequalities. `le_max_left a c` and
`le_max_right a c` bound the lower endpoints by max a c. If h₁ and h₂
bound a and c by z, `max_le h₁ h₂` proves max a c ≤ z.
-/
example (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∃ x : ℕ, (a ≤ x ∧ x ≤ b) ∧ (c ≤ x ∧ x ≤ d)) ↔ (a ≤ d ∧ c ≤ b) := by
  sorry

#check Nat.le_trans
#check le_max_left
#check le_max_right
#check max_le

/-!
## Challenges
-/

/--
Bonus 11. A lower bound that can be approached arbitrarily closely is the
greatest lower bound. Keep the given lower bound, then show that every lower
bound b satisfies b ≤ c.

Apply `le_of_not_gt` to reduce b ≤ c to ¬ c < b. If c < b, try ε = b - c.
Try `have hpos : 0 < b - c`, using `rw [sub_pos]` in its proof.
`add_sub_cancel c b` rewrites c + (b - c) to b. If h proves b ≤ f x,
then `not_lt_of_ge h` proves ¬ f x < b.
-/
example (f : ℝ → ℝ) (c : ℝ)
    (hc : ∀ x : ℝ, c ≤ f x)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, f x < c + ε) :
    (∀ x : ℝ, c ≤ f x) ∧ (∀ b : ℝ, (∀ x : ℝ, b ≤ f x) → b ≤ c) := by
  sorry

#check le_of_not_gt
#check sub_pos
#check add_sub_cancel
#check not_lt_of_ge

/--
Bonus 12. If g ∘ f is bijective and f is surjective, then g is bijective.
For injectivity, lift the two inputs of g to inputs of f. Name the equality
between their images under the composite before using its injectivity.
The expression (g ∘ f) x unfolds to g (f x).
-/
example {α β γ : Type} (f : α → β) (g : β → γ)
    (hf : Function.Surjective f)
    (hcomp : Function.Injective (g ∘ f) ∧ Function.Surjective (g ∘ f)) :
    Function.Injective g ∧ Function.Surjective g := by
  sorry

/-!
Bonus 13. The image of a composition of commuting idempotent functions is
their set of common fixed points. Write the statement and the proof.

Let p, q : ℝ → ℝ. Assume, for every t,
  p (p t) = p t,    q (q t) = q t,    p (q t) = q (p t).
For every y : ℝ, prove that p (q x) = y for some x if and only if
p y = y and q y = y. Name the result `in_range_comp_iff_common_fixed`.

In the forward direction, rewrite with a witness and show separately that
each function fixes p (q x). Decide which proof needs commutativity.
-/

-- Write your theorem here (bonus 13).

/--
Bonus 14. The sum of two convergent sequences converges to the sum of their
limits. Use both convergence hypotheses at ε / 2 and take the maximum of
their cutoffs. Try proving the triangle bound for the error of w n in a
`have`, then combine it with the two error estimates at n.

Useful facts:
* `half_pos hε` proves 0 < ε / 2 from hε : 0 < ε, and `add_halves ε`
  gives ε / 2 + ε / 2 = ε.
* `le_max_left N M`, `le_max_right N M`, and `Nat.le_trans` let you use
  both old cutoffs at n.
* `add_sub_add_comm x y a b` rewrites (x + y) - (a + b) to (x - a) + (y - b).
  Then use `abs_add_le s t` for |s + t| ≤ |s| + |t|.
* `add_lt_add hs ht` adds two strict inequalities. Use `lt_of_le_of_lt`
  to follow a weak inequality by a strict one.
-/
example (u v w : ℕ → ℝ) (a b : ℝ)
    (hu : HasLimit u a) (hv : HasLimit v b) (hw : ∀ n : ℕ, w n = u n + v n) :
    HasLimit w (a + b) := by
  sorry

#check half_pos
#check add_halves
#check le_max_left
#check le_max_right
#check Nat.le_trans
#check add_sub_add_comm
#check abs_add_le
#check add_lt_add
#check lt_of_le_of_lt

/--
Bonus 15. Three pairwise-overlapping intervals have a common point.
Try max a (max c e). Name a separate bound for this maximum at each upper
endpoint. For example, to prove max a (max c e) ≤ b, use the overlaps to
show that a, c and e are all at most b.

Use `Nat.le_trans` to chain inequalities and `max_le` to bound a maximum.
`le_max_left x y` and `le_max_right x y` bound x and y by max x y.
-/
theorem three_intervals_share_a_point (a b c d e f : ℕ)
    (habcd : ∃ x : ℕ, (a ≤ x ∧ x ≤ b) ∧ (c ≤ x ∧ x ≤ d))
    (habef : ∃ x : ℕ, (a ≤ x ∧ x ≤ b) ∧ (e ≤ x ∧ x ≤ f))
    (hcdef : ∃ x : ℕ, (c ≤ x ∧ x ≤ d) ∧ (e ≤ x ∧ x ≤ f)) :
    ∃ x : ℕ, (a ≤ x ∧ x ≤ b) ∧ ((c ≤ x ∧ x ≤ d) ∧ (e ≤ x ∧ x ≤ f)) := by
  sorry

#check Nat.le_trans
#check max_le
#check le_max_left
#check le_max_right

end Lecture3

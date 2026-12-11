module

public import Lecture1.Lecture1
public import Lecture3.Lecture3
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Tactic.Use
public import LeanSearchClient

public section
set_option linter.unusedTactic false

namespace Lecture4

/-!
# 0. Combining named theorems

We prove two facts about increasing functions, then combine them.
A named theorem takes data and proof arguments and returns a proof.
-/

/- Reuse the composition argument from Lecture 2, exercise 15 as a named theorem. -/
theorem increasing_comp (f g : ℝ → ℝ)
    (hf : ∀ x y : ℝ, x ≤ y → f x ≤ f y)
    (hg : ∀ x y : ℝ, x ≤ y → g x ≤ g y) :
    ∀ x y : ℝ, x ≤ y → g (f x) ≤ g (f y) := by
  intro x y hxy
  have hfx : f x ≤ f y := hf x y hxy
  exact hg (f x) (f y) hfx

#check increasing_comp

/- An increasing function bounds its values by its endpoint values. -/
theorem increasing_maps_interval (f : ℝ → ℝ)
    (hf : ∀ x y : ℝ, x ≤ y → f x ≤ f y)
    (a b x : ℝ) (hx : a ≤ x ∧ x ≤ b) : f a ≤ f x ∧ f x ≤ f b := by
  obtain ⟨hax, hxb⟩ := hx
  constructor
  · exact hf a x hax
  · exact hf x b hxb

#check increasing_maps_interval

/-
First name the composite's monotonicity proof with `have`.
Then pass this proof to the interval theorem, together with the point and its bounds.
-/
theorem composition_maps_interval (f g : ℝ → ℝ)
    (hf : ∀ x y : ℝ, x ≤ y → f x ≤ f y)
    (hg : ∀ x y : ℝ, x ≤ y → g x ≤ g y)
    (a b x : ℝ) (hx : a ≤ x ∧ x ≤ b) :
    g (f a) ≤ g (f x) ∧ g (f x) ≤ g (f b) := by
  have hcomp : ∀ u v : ℝ, u ≤ v → g (f u) ≤ g (f v) := by
    apply increasing_comp f g
    · exact hf
    · exact hg
  exact increasing_maps_interval (fun t => g (f t)) hcomp a b x hx

#check composition_maps_interval

/-!
## Theorems already in Mathlib

Mathlib supplies named proofs of many familiar results. Our imports make
them available, and we use them just like the theorems above.
`#check` shows the inputs and conclusion; the next step is finding the name.
-/

#check add_le_add

/-!
# 1. Finding theorems

Recall Bonus 14 from Lecture 3: the sum of two convergent sequences converges.
For a fixed ε > 0, the informal proof has four steps:
1. Use each convergence hypothesis with ε / 2.
2. Take the maximum of the two cutoffs.
3. Rewrite the error of the sum and apply the triangle inequality.
4. Add the error estimates: ε / 2 + ε / 2 = ε.

  |(u n - a) + (v n - b)| ≤ |u n - a| + |v n - b| < ε.

We know the triangle inequality. How do we find its Mathlib name?
-/

/-!
## Search tools

* [Loogle](https://loogle.lean-lang.org/) — search names, constants, or statement patterns.
* [LeanSearch](https://leansearch.net/) — search in mathematical language.
* Moogle: https://www.moogle.ai/ — try the same mathematical description.
* LeanExplore: https://www.leanexplore.com/ — search declarations and inspect their source.
* Mathlib documentation: https://leanprover-community.github.io/mathlib4_docs/

Search → inspect the type with `#check` → supply the theorem's arguments.
For our own theorems, use completion and `#check`; online tools search Mathlib.
-/

/-
Uncomment one query at a time; the search commands use online services.
Loogle accepts a pattern or quoted name fragments. LeanSearch accepts a
sentence ending with a full stop or question mark. Results appear in the Infoview.
-/
-- Loogle website: https://loogle.lean-lang.org/
-- #loogle abs (_ + _) ≤ _
-- #loogle "abs", "add"
-- LeanSearch website: https://leansearch.net/
-- #leansearch "The absolute value of a sum is at most the sum of the absolute values."
-- #search "The absolute value of a sum is at most the sum of the absolute values."

#check abs_add_le

example (s t : ℝ) : |s + t| ≤ |s| + |t| := by
  exact abs_add_le s t

/- Find an identity for a sum minus a sum, then combine it with the inequality. -/
#check add_sub_add_comm

example (u v w : ℕ → ℝ) (a b : ℝ) (n : ℕ)
    (hw : ∀ k : ℕ, w k = u k + v k) :
    |w n - (a + b)| ≤ |u n - a| + |v n - b| := by
  rw [hw n, add_sub_add_comm]
  exact abs_add_le (u n - a) (v n - b)

/-
Search command reference: https://github.com/leanprover-community/LeanSearchClient
There are three search checkpoints below. Try the search before reading the
`#check` hints, then use the fact in your proof. Use earlier exercises by name too.
-/


/-!
# 2. Disjunctions: `left`, `right`, and `rcases`
-/

/- P ∨ Q means “P or Q”. Choose a side with `left` or `right`. Type `\or` for ∨. -/
example (S T : Set ℝ) (x : ℝ) (hx : x ∈ S) : x ∈ S ∪ T := by
  left
  exact hx

example (S T : Set ℝ) (x : ℝ) (hx : x ∈ T) : x ∈ S ∪ T := by
  right
  exact hx

/-
`rcases h with hs | ht` opens one branch for each alternative.
Angle brackets unpack facts in one branch; the vertical bar creates cases.
-/
example (S T U : Set ℝ) (x : ℝ) (hx : x ∈ S ∪ T)
    (hS : S ⊆ U) (hT : T ⊆ U) : x ∈ U := by
  rcases hx with hs | ht
  · exact hS hs
  · exact hT ht

/- `cases` gives the same split, with the constructor names `inl` and `inr`. -/
example (S T U : Set ℝ) (x : ℝ) (hx : x ∈ S ∪ T)
    (hS : S ⊆ U) (hT : T ⊆ U) : x ∈ U := by
  cases hx with
  | inl hs => exact hS hs
  | inr ht => exact hT ht

#check Set.mem_union

/-!
## Exercises 1–4
-/

/- Exercise 1. Swap the sets in a union. Split membership into its two cases. -/
theorem union_mem_swap (S T : Set ℝ) (x : ℝ) (hx : x ∈ S ∪ T) :
    x ∈ T ∪ S := by
  sorry

/- Exercise 2. A union is contained in any set containing both parts. -/
theorem union_subset_of_two_subsets (S T U : Set ℝ) (hS : S ⊆ U) (hT : T ⊆ U) :
    S ∪ T ⊆ U := by
  sorry

#check union_subset_of_two_subsets

/-
Exercise 3. Taking unions preserves containment.
Use exercise 2; supply its two inclusions using `left` and `right`.
-/
theorem union_mono (S T U V : Set ℝ) (hST : S ⊆ T) (hUV : U ⊆ V) :
    S ∪ U ⊆ T ∪ V := by
  sorry

/-
Exercise 4. A union of two upper-bounded sets is upper-bounded.
Choose max A B. Use exercise 2 with the target set {x : ℝ | x ≤ max A B}.
-/
theorem union_bounded_above (S T : Set ℝ)
    (hS : ∃ A : ℝ, ∀ x : ℝ, x ∈ S → x ≤ A)
    (hT : ∃ B : ℝ, ∀ x : ℝ, x ∈ T → x ≤ B) :
    ∃ M : ℝ, ∀ x : ℝ, x ∈ S ∪ T → x ≤ M := by
  sorry

/- Search 1: find the two bounds on a maximum, then inspect the hints. -/
-- #leansearch "Each of two real numbers is at most their maximum."
#check le_max_left
#check le_max_right
#check le_trans


/-!
# 3. Negation, `False`, and `exfalso`
-/

/-
¬ P means P → False. To prove a negation, assume P with `intro`.
If hnp : ¬ P and hp : P, then `hnp hp` proves False. Type `\not` for ¬.
-/
example (S T : Set ℝ) (x : ℝ) (hST : S ⊆ T) (hx : x ∉ T) : x ∉ S := by
  intro hs
  exact hx (hST hs)

/- x ≠ y means ¬ (x = y). Injectivity turns equal outputs into equal inputs. -/
theorem injective_preserves_ne (f : ℝ → ℝ) (hf : Function.Injective f)
    (x y : ℝ) (hxy : x ≠ y) : f x ≠ f y := by
  intro hfx
  exact hxy (hf hfx)

/- `exfalso` changes the goal to False, without adding any hypothesis. -/
example (S : Set ℝ) (x : ℝ) (hx : x ∈ S) (hnx : x ∉ S) : x ∈ Sᶜ := by
  exfalso
  exact hnx hx

/- `contradiction` closes a goal when the context contains an immediate contradiction. -/
example (S T : Set ℝ) (x : ℝ) (hx : x ∈ S) (hnx : x ∉ S) : x ∈ T := by
  contradiction

#check False.elim

/-!
## Exercises 5–8
-/

/- Exercise 5. A point outside a union is outside its first set. -/
theorem not_mem_left_of_not_mem_union (S T : Set ℝ) (x : ℝ)
    (hx : x ∉ S ∪ T) : x ∉ S := by
  sorry

/-
Exercise 6. A point outside a union is outside both sets.
Use exercise 5 twice; exercise 1 can swap the membership needed in one direction.
-/
theorem not_mem_union_parts (S T : Set ℝ) (x : ℝ) (hx : x ∉ S ∪ T) :
    x ∉ S ∧ x ∉ T := by
  sorry

/-
Exercise 7. A reversed interval is contained in every set, because it is empty.
Introduce a point in the interval, use `exfalso`, and contradict b < a.
-/
theorem reversed_interval_subset (a b : ℝ) (hba : b < a) (S : Set ℝ) :
    {x : ℝ | a ≤ x ∧ x ≤ b} ⊆ S := by
  sorry

/- Search 2: choose a search tool to find the order facts needed for the contradiction. -/
-- #loogle ?a < ?b → ?b ≤ ?c → ?a < ?c
-- Too many specialized hits? Add a filter for general order lemmas:
-- #loogle Preorder, ?a < ?b → ?b ≤ ?c → ?a < ?c
#check lt_of_lt_of_le
#check lt_irrefl

/-
Exercise 8. An injective function fixing zero sends nonzero inputs to nonzero outputs.
Use `injective_preserves_ne`, then rewrite with hf0.
-/
theorem nonzero_image (f : ℝ → ℝ) (hf : Function.Injective f) (hf0 : f 0 = 0)
    (x : ℝ) (hx : x ≠ 0) : f x ≠ 0 := by
  sorry

#check injective_preserves_ne


/-!
# 4. `by_cases` and `by_contra`
-/

/-
`by_cases h : P` creates branches with h : P and h : ¬ P.
Use `classical` to split on arbitrary propositions, such as set membership.
-/
example (S : Set ℝ) (x : ℝ) : x ∈ S ∪ Sᶜ := by
  classical
  by_cases hx : x ∈ S
  · left
    exact hx
  · right
    exact hx

#check Set.mem_compl_iff

/- `by_contra h` assumes the negation of the goal and leaves False; it uses classical logic. -/
example (a b : ℝ) (h : ∀ c : ℝ, c < a → c < b) : a ≤ b := by
  by_contra hab
  have hba : b < a := lt_of_not_ge hab
  have hbb : b < b := h b hba
  exact (lt_irrefl b) hbb

#check lt_of_not_ge

/-!
## Exercises 9–12
-/

/- Exercise 9. Split on x ∈ T to put a point of S in one of the two pieces. -/
theorem mem_split_by_set (S T : Set ℝ) (x : ℝ) (hx : x ∈ S) :
    x ∈ (S ∩ T) ∪ (S ∩ Tᶜ) := by
  sorry

/-
Exercise 10. A weak inequality is either strict or an equality.
Use `by_cases h : a = b`, and find a lemma for the other branch.
-/
theorem lt_or_eq_of_le (a b : ℝ) (hab : a ≤ b) : a < b ∨ a = b := by
  sorry

/- Search 3: formulate your own query. Which hypotheses must the result accept? -/
#check lt_of_le_of_ne

/-
Exercise 11. If S has no positive point, all its points are nonpositive.
After introducing a point of S, use `by_contra` and construct a forbidden witness.
-/
theorem nonpositive_of_no_positive (S : Set ℝ)
    (h : ¬ ∃ x : ℝ, x ∈ S ∧ 0 < x) : ∀ x : ℝ, x ∈ S → x ≤ 0 := by
  sorry

#check lt_of_not_ge

/-
Exercise 12. Increasing f and g, with g (f 0) > 0, give g (f x) > 0 for x ≥ 0.
Reuse `increasing_comp`; name the resulting comparison with `have`.
-/
theorem positive_composite_on_nonnegative (f g : ℝ → ℝ)
    (hf : ∀ x y : ℝ, x ≤ y → f x ≤ f y)
    (hg : ∀ x y : ℝ, x ≤ y → g x ≤ g y)
    (h0 : 0 < g (f 0)) : ∀ x : ℝ, 0 ≤ x → 0 < g (f x) := by
  sorry

#check increasing_comp
#check lt_of_lt_of_le


/-!
# 5. Pushing negations and taking contrapositives
-/

/-
`push Not` moves negations through quantifiers and simplifies order relations.
Older notes call it `push_neg`; that spelling is deprecated in our Mathlib.
For example, `push_neg at h` is now `push Not at h`.
-/
example (f : ℝ → ℝ) (h : ¬ ∀ x : ℝ, f x ≤ 0) : ∃ x : ℝ, 0 < f x := by
  push Not at h
  exact h

/- For a negated conjunction, use `by_cases` and build the contradiction directly. -/
example (S T : Set ℝ) (x : ℝ) (h : ¬ (x ∈ S ∧ x ∈ T)) : x ∉ S ∨ x ∉ T := by
  classical
  by_cases hs : x ∈ S
  · right
    intro ht
    apply h
    constructor
    · exact hs
    · exact ht
  · left
    exact hs

/-
`contrapose` changes P → Q into ¬ Q → ¬ P; `contrapose!` also simplifies negations.
With `contrapose! h`, h : P and goal Q become h : ¬ Q and goal ¬ P, simplified.
-/
example (a b : ℝ) (h : a + 1 < b + 1) : a < b := by
  contrapose! h
  exact add_le_add h (le_refl 1)

#check add_le_add
#check le_refl

/-!
## Exercises 13–15
-/

/-
Exercise 13. No point of S exceeds M, so M is an upper bound.
Revisit exercise 11 with a general bound, now using `push Not at h`.
-/
theorem upper_bound_of_no_above (S : Set ℝ) (M : ℝ)
    (h : ¬ ∃ x : ℝ, x ∈ S ∧ M < x) : ∀ x : ℝ, x ∈ S → x ≤ M := by
  sorry

/-
Exercise 14. Strictly ordered outputs of an increasing composite give ordered inputs.
Use `contrapose! h`, then apply `increasing_comp` with the reversed inputs.
-/
theorem input_lt_of_composite_lt (f g : ℝ → ℝ)
    (hf : ∀ x y : ℝ, x ≤ y → f x ≤ f y)
    (hg : ∀ x y : ℝ, x ≤ y → g x ≤ g y)
    (a b : ℝ) (h : g (f a) < g (f b)) : a < b := by
  sorry

#check increasing_comp

/-
Exercise 15. A function above an unbounded function is unbounded too.
Push negations in hf and the goal. For each proposed bound M, find an input
where f exceeds M, then use hfg. Reuse an order theorem found earlier.
-/
theorem not_bounded_above_of_le (f g : ℝ → ℝ)
    (hfg : ∀ x : ℝ, f x ≤ g x)
    (hf : ¬ ∃ M : ℝ, ∀ x : ℝ, f x ≤ M) :
    ¬ ∃ M : ℝ, ∀ x : ℝ, g x ≤ M := by
  sorry


/-!
# Bonus exercises

Use the tactics from Lectures 2–4. The #check lines supply useful library
names. Try reading their types before looking back at a hint.

## Mixed practice
-/

/--
Bonus 1. Intersection distributes over union.
Unpack membership and split the union into its two cases in each direction.
-/
example (S T U : Set ℝ) (x : ℝ) :
    x ∈ (S ∪ T) ∩ U ↔ x ∈ (S ∩ U) ∪ (T ∩ U) := by
  sorry

/--
Bonus 2. A function reflecting weak inequalities is strictly increasing.
Use `contrapose! hab`, then apply hreflect with the reversed inputs.
-/
example (f : ℝ → ℝ)
    (hreflect : ∀ x y : ℝ, f x ≤ f y → x ≤ y)
    (a b : ℝ) (hab : a < b) : f a < f b := by
  sorry

/--
Bonus 3. Preimages preserve unions.
Use `Set.ext`, then split membership into cases in both directions.
-/
example {α β : Type} (f : α → β) (S T : Set β) :
    f ⁻¹' (S ∪ T) = (f ⁻¹' S) ∪ (f ⁻¹' T) := by
  sorry

#check Set.ext
#check Set.mem_preimage

/--
Bonus 4. Failure of surjectivity gives a missing output.
Use `unfold Function.Surjective at hf`, then `push Not at hf`.
-/
example {α β : Type} (f : α → β) (hf : ¬ Function.Surjective f) :
    ∃ y : β, ∀ x : α, f x ≠ y := by
  sorry

#check Function.Surjective

/--
Bonus 5. Two eventually nonzero sequences have an eventually nonzero product.
Choose the maximum cutoff; name both index comparisons and use `mul_ne_zero`.
-/
example (u v : ℕ → ℝ)
    (hu : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u n ≠ 0)
    (hv : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → v n ≠ 0) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → u n * v n ≠ 0 := by
  sorry

#check mul_ne_zero
#check le_max_left
#check le_max_right
#check Nat.le_trans

/-!
## Longer proofs
-/

/--
Bonus 6. The complement of a union is the intersection of the complements.
Use `Set.ext`. Reuse exercise 6 in the forward direction; split cases in the reverse.
-/
example (S T : Set ℝ) : (S ∪ T)ᶜ = Sᶜ ∩ Tᶜ := by
  sorry

#check Set.ext
#check Set.mem_compl_iff

/--
Bonus 7. An injective function preserves set differences.
Unpack image witnesses; injectivity identifies preimages in the forward direction.
Membership in S \ T means membership in S and nonmembership in T.
-/
example {α β : Type} (f : α → β) (hf : Function.Injective f) (S T : Set α) :
    f '' (S \ T) = (f '' S) \ (f '' T) := by
  sorry

#check Set.mem_image
#check Set.mem_diff

/--
Bonus 8. An injective function fixing zero detects a zero product.
Split on a = 0. In the other branch, use exercise 8 and `mul_ne_zero`
to rule out b ≠ 0.
-/
example (f : ℝ → ℝ) (hf : Function.Injective f) (hf0 : f 0 = 0)
    (a b : ℝ) (h : f (a * b) = 0) : a = 0 ∨ b = 0 := by
  sorry

#check mul_ne_zero

/--
Bonus 9. Adding a nonnegative function preserves failure of an upper bound.
Reuse exercise 15 after proving f x ≤ f x + g x at every input.
-/
example (f g : ℝ → ℝ)
    (hf : ¬ ∃ M : ℝ, ∀ x : ℝ, f x ≤ M)
    (hg : ∀ x : ℝ, 0 ≤ g x) :
    ¬ ∃ M : ℝ, ∀ x : ℝ, f x + g x ≤ M := by
  sorry

#check le_add_of_nonneg_right
#check lt_of_lt_of_le

/--
Bonus 10. Containment is equivalent to having no point outside the other set.
For the reverse implication, use `by_contra` and construct the forbidden witness.
-/
example {α : Type} (S T : Set α) :
    S ⊆ T ↔ ¬ ∃ x : α, x ∈ S ∧ x ∉ T := by
  sorry

/-!
## Challenges
-/

/--
Bonus 11. Turn Lecture 1's composition theorem into a statement about noninjectivity.
Split on injectivity of f and use `inj_comp` from Lecture 1 if both factors are injective.
-/
example (f g : ℝ → ℝ) (h : ¬ Function.Injective (g ∘ f)) :
    ¬ Function.Injective f ∨ ¬ Function.Injective g := by
  sorry

#check inj_comp

/-- The ε–N definition from Lecture 3, repeated here for the next exercises. -/
def HasLimit (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |u n - L| < ε

/--
Bonus 12. Spell out failure to converge to L.
Unfold `HasLimit` in hu and push negations. Why may n depend on N?
-/
example (u : ℕ → ℝ) (L : ℝ) (hu : ¬ HasLimit u L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ |u n - L| := by
  sorry

/-!
Bonus 13. Write the statement and proof: unequal sets S, T : Set ℝ have a point
in exactly one of them. Use (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S), and name
the theorem `exists_distinguishing_point`. Try `by_contra` and `Set.ext`.
-/

#check Set.ext

-- Write your theorem here (bonus 13).

/--
Bonus 14. A sequence has at most one limit.
Assume a ≠ b and use ε = |a - b| / 2 at a common cutoff. Show
|a - b| ≤ |u n - a| + |u n - b| < |a - b|, a contradiction.
The checks below supply positivity, the triangle bound, and the rewrites.
-/
example (u : ℕ → ℝ) (a b : ℝ) (ha : HasLimit u a) (hb : HasLimit u b) :
    a = b := by
  sorry

#check abs_pos
#check sub_ne_zero
#check half_pos
#check le_max_left
#check le_max_right
#check abs_add_le
#check sub_add_sub_cancel
#check abs_sub_comm
#check add_lt_add
#check add_halves
#check lt_of_le_of_lt
#check lt_irrefl

/-!
Bonus 15. Write the statement and proof: an increasing involution f : ℝ → ℝ
is the identity. State monotonicity and f (f x) = x explicitly; name the result
`monotone_involution_eq_self`. Split on x ≤ f x and use antisymmetry.
-/

#check le_of_not_ge
#check le_antisymm

-- Write your theorem here (bonus 15).

end Lecture4

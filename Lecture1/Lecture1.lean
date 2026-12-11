module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Set.Image
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring.RingNF

public section

open Function

/-!
## 1. Composition of injective functions

Let f, g : ℝ → ℝ be injective. Prove that g ∘ f is injective.
-/
theorem inj_comp (f g : ℝ → ℝ) (hf : Injective f) (hg : Injective g) :
    Injective (g ∘ f) := by
  --unfold Injective
  intro x y hxy
  --unfold Injective at hg
  specialize hg hxy
  --unfold Injective at hf
  specialize hf hg
  exact hf


/-!
## 2. Composition of surjective functions

Let f, g : ℝ → ℝ be surjective. Prove that g ∘ f is surjective.
-/


/-!
## 3. Sum of bounded functions

Let f, g : ℝ → ℝ be bounded. Prove that the function x ↦ f(x) + g(x) is bounded.
-/


/-!
## 4. Limits of sequences: definition and a first example

A sequence u : ℕ → ℝ has limit L ∈ ℝ if, for every ε > 0, there exists
N ∈ ℕ such that |u(n) − L| < ε for every n ≥ N.

Then prove that, for every c ∈ ℝ, the constant sequence u(n) = c has limit c.
-/


/-!
## 5. Reflecting a convergent sequence

Let u : ℕ → ℝ have limit L, and let c ∈ ℝ.
Prove that the sequence v(n) = c − u(n) has limit c − L.
-/


/-!
## 6. Changing finitely many terms

Let u, v : ℕ → ℝ. Suppose u has limit L and there exists N₀ ∈ ℕ
such that v(n) = u(n) for every n ≥ N₀.
Prove that v also has limit L.
-/


/-!
## 7. Sum of convergent sequences

Let u, v : ℕ → ℝ have limits a and b, respectively.
Prove that the sequence w(n) = u(n) + v(n) has limit a + b.
-/


/-!
## 8. Image of an intersection

Let f : ℝ → ℝ and let S, T be subsets of ℝ.
Prove that f(S ∩ T) ⊆ f(S) ∩ f(T).
-/


/-!
## 9. Image of an intersection under an injective function

Let f : ℝ → ℝ be injective and let S, T be subsets of ℝ.
Prove that f(S ∩ T) = f(S) ∩ f(T).
-/


/-!
## 10. Preimage of an intersection

Let f : ℝ → ℝ and let U, V be subsets of ℝ.
Prove that f⁻¹(U ∩ V) = f⁻¹(U) ∩ f⁻¹(V).
-/


/-!
## 11. Image of a union

Let f : ℝ → ℝ and let S, T be subsets of ℝ.
Prove that f(S ∪ T) = f(S) ∪ f(T).
-/

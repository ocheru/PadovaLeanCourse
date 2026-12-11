module

public import Mathlib.Tactic.Ring.RingNF

public section

namespace Lecture1

def Divides (a n : Nat) : Prop :=
  ∃ k : Nat, n = a * k

theorem sixToThree (n : Nat) (h : Divides 6 n) : Divides 3 n := by
  obtain ⟨k, hk⟩ := h
  refine ⟨2 * k, ?_⟩
  calc
    n = 6 * k := hk
    _ = 3 * (2 * k) := by ring

theorem threeToNineSquare (n : Nat) (h : Divides 3 n) :
    Divides 9 (n * n) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k * k, ?_⟩
  rw [hk]
  ring

theorem sixToNineSquare (n : Nat) (h : Divides 6 n) :
    Divides 9 (n * n) :=
  threeToNineSquare n (sixToThree n h)

end Lecture1

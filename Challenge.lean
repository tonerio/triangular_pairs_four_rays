/-
Copyright 2026 tonerio.
The definitions `Nat.triangular` and `Arxiv.«2608.27697».HasTriangularPair` are copied from
Formal Conjectures, revision 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6,
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-! The triangular pair predicate is from Formal Conjectures, revision 280e5a84. -/
namespace Nat

def triangular (n : ℕ) : ℕ :=
  n * (n + 1) / 2

end Nat

namespace Arxiv.«2608.27697»

/-- The integer `n` admits a $D(n)$ pair of triangular numbers: two positive triangular numbers
$T_a$ and $T_b$, not necessarily distinct, whose product plus `n` equals a positive perfect
square $s^2$. The equation is evaluated in $\mathbb{Z}$. -/
def HasTriangularPair (n : ℤ) : Prop :=
  ∃ a b : ℕ, ∃ s : ℤ, 0 < a ∧ 0 < b ∧ 0 < s ∧
    (Nat.triangular a : ℤ) * (Nat.triangular b : ℤ) + n = s ^ 2

end Arxiv.«2608.27697»

open Arxiv.«2608.27697»
namespace TriangularPairs

abbrev T (a : ℕ) : ℤ := Nat.triangular a

def Split (d : ℕ) : Prop := d % 8 = 1 ∨ d % 8 = 7

def Everywhere (n : ℤ) : Prop :=
  ∀ m H : ℕ, 0 < m → ∃ a b : ℕ, ∃ s : ℤ,
    H < a ∧ a < b ∧ (H:ℤ) < s ∧ T a*T b+n ≡ s^2 [ZMOD (m:ℤ)]

set_option warn.sorry false

theorem four_ray_classification {p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : Odd u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ u → Split q) (h : 4*u^2 < 79*p+801) :
    HasTriangularPair (2*((p:ℤ)*u)^2) ↔
      4*u^2=17*p+33 ∨ 4*u^2=31*p+129 ∨ 4*u^2=41*p+201 ∨ 4*u^2=49*p+57 := by
  sorry

theorem sharp_obstruction {p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : Odd u)
    (hgood : ∀ q : ℕ, q.Prime → q ∣ u → Split q)
    (h : HasTriangularPair (2*((p:ℤ)*u)^2)) : 17*p+33 ≤ 4*u^2 := by
  sorry

theorem local_iff (n : ℤ) : Everywhere n ↔ n%9 ≠ 2 ∧ n%9 ≠ 5 := by
  sorry

theorem local_global_gap (u : ℕ) (hu : Odd u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ u → Split q) :
    {n : ℤ | 0<n ∧ n%9=8 ∧ Everywhere n ∧ ¬ HasTriangularPair n ∧
      ∃ p : ℕ, p.Prime ∧ jacobiSym 2 p = -1 ∧ n=2*((p:ℤ)*u)^2}.Infinite := by
  sorry

end TriangularPairs

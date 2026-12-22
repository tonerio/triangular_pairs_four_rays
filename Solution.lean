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
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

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

/-! A uniform, finite fundamental region for positive triangular-pair shifts.
The descent is on the sum of the two original indices. Coefficients stay integral. -/

open Arxiv.«2608.27697»
namespace TriangularPairs

abbrev T (a : ℕ) : ℤ := Nat.triangular a

theorem twice (a : ℕ) : 2 * Nat.triangular a = a * (a + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))

theorem twoT (a : ℕ) : 2*T a = (a : ℤ)*(a+1) := by exact_mod_cast twice a

theorem eightT (a : ℕ) : 8*T a + 1 = (2*(a:ℤ)+1)^2 := by
  linear_combination 4 * twoT a

/-- The signed index c is folded by c ↦ −1−c when c is negative. -/
theorem fold_odd (c : ℤ) : ∃ d : ℕ, 2*(d:ℤ)+1 = |2*c+1| := by
  rcases le_or_gt 0 c with h|h
  · exact ⟨c.toNat, by rw [abs_of_nonneg (by omega)]; omega⟩
  · exact ⟨(-1-c).toNat, by rw [abs_of_neg (by omega)]; omega⟩

theorem markoff {a b : ℕ} {s n : ℤ} (h : T a*T b+n=s^2) :
    (8*s)^2 = ((2*(a:ℤ)+1)^2-1)*((2*(b:ℤ)+1)^2-1)+64*n := by
  rw [← eightT, ← eightT]
  linear_combination -64 * h

/-- A mutation preserving the shift without any nonvanishing assumption. -/
theorem mutate {a b d : ℕ} {s n : ℤ} (h : T a*T b+n=s^2)
    (hd : 2*(d:ℤ)+1 = |(2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*s|) :
    T a*T d+n = (T a*(2*(b:ℤ)+1)-(2*(a:ℤ)+1)*s)^2 := by
  let x := 2*(a:ℤ)+1
  let y := 2*(b:ℤ)+1
  have ha : 8*T a+1 = x^2 := eightT _
  have hb : 8*T b+1 = y^2 := eightT _
  have hh : 8*T d+1 = (x*y-8*s)^2 := by
    rw [eightT,hd,sq_abs]
  have hc : T d = T a*y^2 + T b - 2*x*y*s + 8*s^2 := by
    apply mul_left_cancel₀ (show (8:ℤ) ≠ 0 by decide)
    linear_combination hh - y^2 * ha - hb
  change T a*T d+n = (T a*y-x*s)^2
  rw [hc]
  linear_combination h + s^2 * ha

/-- Minimality forces the negative branch of the reflected point. -/
theorem large_root {a b d : ℕ} {s n : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (hn : 0 < n) (hs : 0 < s) (h : T a*T b+n=s^2) (hbd : b ≤ d)
    (hd : 2*(d:ℤ)+1 = |(2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*s|) :
    (2*(a:ℤ)+2)*(2*(b:ℤ)+1) ≤ 8*s := by
  let x := 2*(a:ℤ)+1
  let y := 2*(b:ℤ)+1
  have hx : 3 ≤ x := by unfold x; omega
  have hy : x ≤ y := by unfold x y; omega
  have hh : (8*s)^2 = (x^2-1)*(y^2-1)+64*n := markoff h
  have hl : (x-1)*y < 8*s := by
    by_contra! he
    have h₂ := mul_self_le_mul_self (by omega : 0 ≤ 8*s) he
    have h₃ : x*x ≤ y*y := mul_self_le_mul_self (by omega) hy
    have h₄ : 2*y^2 ≤ (x-1)*y^2 :=
      mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
    nlinarith only [hn,h₂,h₃,h₄,hh,sq_nonneg y]
  change (x+1)*y ≤ 8*s
  change 2*(d:ℤ)+1 = |x*y-8*s| at hd
  have hb : y ≤ 2*(d:ℤ)+1 := by unfold y; omega
  rcases le_or_gt 0 (x*y-8*s) with h0|h0
  · rw [abs_of_nonneg h0] at hd
    linarith
  · rw [abs_of_neg h0] at hd
    linarith

def cost (a b : ℕ) : ℕ := (a+1)*(2*b+1)^2 + a*(a+1)

theorem cost_le {a b : ℕ} {s n : ℤ} (h : T a*T b+n=s^2)
    (hr : (2*(a:ℤ)+2)*(2*(b:ℤ)+1) ≤ 8*s) : (cost a b : ℤ) ≤ 16*n := by
  have h₂ := mul_self_le_mul_self (by positivity) hr
  unfold cost
  push_cast
  linarith only [markoff h,h₂]

def Witness (n : ℤ) (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ ∃ s : ℤ, 0 < s ∧ T a*T b+n=s^2

theorem Witness.swap {n : ℤ} {a b : ℕ} (h : Witness n a b) : Witness n b a := by
  obtain ⟨ha,hb,s,hs,he⟩ := h
  exact ⟨hb,ha,s,hs,by rw [mul_comm]; exact he⟩

theorem Witness.pair {n : ℤ} {a b : ℕ} (h : Witness n a b) : HasTriangularPair n := by
  obtain ⟨ha,hb,s,hs,he⟩ := h
  exact ⟨a,b,s,ha,hb,hs,he⟩

theorem minimal {n : ℤ} (h : HasTriangularPair n) :
    ∃ a b, Witness n a b ∧ a ≤ b ∧ ∀ i j, Witness n i j → a+b ≤ i+j := by
  classical
  have he : ∃ r : ℕ, ∃ a b, Witness n a b ∧ a+b=r := by
    obtain ⟨a,b,s,ha,hb,hs,h₀⟩ := h
    exact ⟨a+b,a,b,⟨ha,hb,s,hs,h₀⟩,rfl⟩
  obtain ⟨a,b,hw,hc⟩ := Nat.find_spec he
  have hl (i j : ℕ) (hij : Witness n i j) : a+b ≤ i+j :=
    hc.trans_le (Nat.find_min' he ⟨i,j,hij,rfl⟩)
  rcases le_total a b with hab|hab
  · exact ⟨a,b,hw,hab,hl⟩
  · exact ⟨b,a,hw.swap,hab,by rw [add_comm b a]; exact hl⟩

/-- A finite bound, not a heuristic search cutoff. -/
theorem fundamental {n : ℤ} (hn : 0 < n) (hns : ∀ s : ℤ, n ≠ s^2) :
    HasTriangularPair n ↔ ∃ a b : ℕ, Witness n a b ∧ a ≤ b ∧ (cost a b : ℤ) ≤ 16*n := by
  refine ⟨fun h => ?_,fun ⟨_,_,hw,_,_⟩ => hw.pair⟩
  obtain ⟨a,b,hw,hab,hm⟩ := minimal h
  refine ⟨a,b,hw,hab,?_⟩
  obtain ⟨ha,_,s,hs,h⟩ := hw
  obtain ⟨d,hd⟩ := fold_odd (2*(a:ℤ)*b+a+b-4*s)
  rw [show 2*(2*(a:ℤ)*b+a+b-4*s)+1=(2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*s by ring] at hd
  let z := T a*(2*(b:ℤ)+1)-(2*(a:ℤ)+1)*s
  have he : T a*T d+n=z^2 := mutate h hd
  have hd0 : 0 < d := by
    by_contra! hh
    have hz : d=0 := by omega
    rw [hz,show T 0 = 0 from rfl,mul_zero,zero_add] at he
    exact hns _ he
  have hz0 : 0 < |z| := by
    have ht : 0 ≤ T a*T d := by unfold T; positivity
    exact abs_pos.mpr (fun h0 => by rw [h0] at he; nlinarith)
  have hbd := Nat.le_of_add_le_add_left (hm a d ⟨ha,hd0,|z|,hz0,by rwa [sq_abs]⟩)
  exact cost_le h (large_root ha hab hn hs h hbd hd)

end TriangularPairs

/-! The mod-8 splitting character of 2, and an asymmetric mod-16 obstruction.
One factor may have *one* exceptional odd prime; the other has none. -/

namespace TriangularPairs

def Split (d : ℕ) : Prop := d % 8 = 1 ∨ d % 8 = 7

/-- All primes apart from p on the odd support of m split in the character of 2. -/
def Supported (m p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → q ∣ m → q ≠ p → Split q

theorem split_mul {a b : ℕ} (ha : Split a) (hb : Split b) : Split (a*b) := by
  unfold Split at *
  rw [Nat.mul_mod]
  rcases ha with h|h <;> rcases hb with g|g <;> rw [h,g] <;> decide

theorem split_of_primes (d : ℕ) (h : Odd d)
    (hf : ∀ q : ℕ, q.Prime → q ∣ d → Split q) : Split d := by
  induction d using Nat.recOnMul with
  | zero => simp at h
  | one => exact Or.inl rfl
  | prime p hp => exact hf p hp (dvd_refl _)
  | mul a b ia ib =>
    have ha := Nat.dvd_mul_right a b
    have hb := Nat.dvd_mul_left b a
    exact split_mul (ia (h.of_dvd_nat ha) fun q hq hqa => hf q hq (hqa.trans ha))
      (ib (h.of_dvd_nat hb) fun q hq hqb => hf q hq (hqb.trans hb))

/-- This is the only quadratic reciprocity input. -/
theorem chi_two {q : ℕ} (ho : Odd q) (hs : IsSquare (2 : ZMod q)) : Split q := by
  by_contra hn
  have hj : jacobiSym 2 q = -1 := by
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight]
    unfold Split at hn
    have h2 := Nat.odd_iff.mp ho
    simp [h2, hn]
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj (by simpa using hs)

theorem split_or_exception {a b m p : ℕ} {s : ℤ} (hm : Supported m p)
    (he : T a*T b+2*(m:ℤ)^2=s^2) {q : ℕ} (hq : q.Prime) (ho : Odd q)
    (hd : q ∣ Nat.triangular a) (hqp : q ≠ p) : Split q := by
  by_cases hqm : q ∣ m
  · exact hm q hq ho hqm hqp
  have : Fact q.Prime := ⟨hq⟩
  have hu : (m : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m q).mp hqm
  have hred := congrArg (fun z : ℤ => (z : ZMod q)) he
  unfold T at hred
  push_cast at hred
  rw [(ZMod.natCast_eq_zero_iff _ q).mpr hd, zero_mul, zero_add] at hred
  apply chi_two ho
  refine ⟨(s:ZMod q) / (m:ZMod q), ?_⟩
  rw [← sq, div_pow, ← hred, mul_div_cancel_right₀ _ (pow_ne_zero 2 hu)]

/-- Check the odd part only for valuations 0,1,2. Higher valuations need no test. -/
def gate (x : ℕ) : Prop :=
  x%8=0 ∨ x%8=1 ∨ x%8=7 ∨ x%16=2 ∨ x%16=14 ∨ x%32=4 ∨ x%32=28

instance (x : ℕ) : Decidable (gate x) := by unfold gate; infer_instance

theorem gate_of_odd_parts {x : ℕ} (h : ∀ d : ℕ, Odd d → d ∣ x → Split d) : gate x := by
  unfold gate
  by_cases h1 : x%2=1
  · have := h x (Nat.odd_iff.mpr h1) (dvd_refl _)
    unfold Split at this
    omega
  by_cases h2 : (x/2)%2=1
  · have := h (x/2) (Nat.odd_iff.mpr h2) ⟨2,by omega⟩
    unfold Split at this
    omega
  by_cases h4 : (x/4)%2=1
  · have := h (x/4) (Nat.odd_iff.mpr h4) ⟨4,by omega⟩
    unfold Split at this
    omega
  omega

theorem gate_of_miss {a b m p x : ℕ} {s : ℤ} (hm : Supported m p)
    (he : T a*T b+2*(m:ℤ)^2=s^2) (hx : x ∣ a*(a+1)) (hu : ¬p ∣ x) : gate x := by
  apply gate_of_odd_parts
  intro d ho hd
  apply split_of_primes d ho
  intro q hq hqd
  have hqx := hqd.trans hd
  have hqo := ho.of_dvd_nat hqd
  have hqt : q ∣ Nat.triangular a := by
    apply (Nat.coprime_two_right.mpr hqo).dvd_of_dvd_mul_left
    rw [twice]
    exact hqx.trans hx
  exact split_or_exception hm he hq hqo hqt (by rintro rfl; contradiction)

def strong (r : ℕ) : Prop := r%4=0 ∨ r%8=1
def weak (r : ℕ) : Prop := r%8 ≠ 7 ∧ r%16 ≠ 2 ∧ r%16 ≠ 14
instance (r : ℕ) : Decidable (strong r) := by unfold strong; infer_instance
instance (r : ℕ) : Decidable (weak r) := by unfold weak; infer_instance

theorem mask32 (i : Fin 32) :
    ((gate i.val ∧ gate (i.val+1)) → strong (Nat.triangular i.val)) ∧
    ((gate i.val ∨ gate (i.val+1)) → weak (Nat.triangular i.val)) := by
  revert i
  decide +kernel

theorem masks (a : ℕ) :
    ((gate a ∧ gate (a+1)) → strong (Nat.triangular a)) ∧
    ((gate a ∨ gate (a+1)) → weak (Nat.triangular a)) := by
  have e : Nat.triangular a %16 = Nat.triangular (a%32) %16 := by
    have h : a ≡ a%32 [MOD 32] := by unfold Nat.ModEq; simp
    have he := h.mul (h.add_right 1)
    unfold Nat.ModEq at he
    unfold Nat.triangular
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    exact congrArg (· / 2) he
  have hi := mask32 ⟨a%32,by omega⟩
  change ((gate (a%32) ∧ gate (a%32+1)) → strong (Nat.triangular (a%32))) ∧
    ((gate (a%32) ∨ gate (a%32+1)) → weak (Nat.triangular (a%32))) at hi
  have h1 : gate (a%32) ↔ gate a := by unfold gate; omega
  have h2 : gate (a%32+1) ↔ gate (a+1) := by unfold gate; omega
  rw [h1,h2] at hi
  constructor
  · intro h
    have := hi.1 h
    unfold strong at *
    omega
  · intro h
    have := hi.2 h
    unfold weak at *
    omega

theorem mod16_table (i j : Fin 16) (h : strong i.val) (g : weak j.val) :
    (i.val*j.val+2)%16 ∉ ({0,1,4,9} : Finset ℕ) := by
  revert i j
  decide +kernel

theorem obstruction {a b m : ℕ} (ha : strong a) (hb : weak b) (hm : Odd m) (s : ℕ) :
    a*b + 2*m^2 ≠ s^2 := by
  intro he
  have ht : ∀ i : Fin 16, i.val%2=1 → (2*i.val^2)%16=2 := by decide +kernel
  have hs : ∀ i : Fin 16, i.val^2%16 ∈ ({0,1,4,9} : Finset ℕ) := by decide +kernel
  have mx (x : ℕ) : x ≡ x%16 [MOD 16] := by unfold Nat.ModEq; simp
  have mc : 2*m^2 ≡ 2 [MOD 16] := by
    refine (((mx m).pow 2).mul_left 2).trans ?_
    exact ht ⟨m%16,by omega⟩ (by change m%16%2=1; have := Nat.odd_iff.mp hm; omega)
  have hc' := ((mx a).mul (mx b)).add mc
  rw [he] at hc'
  have hc := hc'.symm.trans ((mx s).pow 2)
  have ha' : strong (a%16) := by unfold strong at *; omega
  have hb' : weak (b%16) := by unfold weak at *; omega
  apply mod16_table ⟨a%16,by omega⟩ ⟨b%16,by omega⟩ ha' hb'
  change (a%16*(b%16)+2)%16 ∈ _
  unfold Nat.ModEq at hc
  rw [hc]
  exact hs ⟨s%16,by omega⟩

/-- A single exceptional prime must hit *both* triangular products. -/
theorem hit {a b m p : ℕ} {s : ℤ} (hm : Supported m p) (ho : Odd m) (hp : p.Prime)
    (he : T a*T b+2*(m:ℤ)^2=s^2) : p ∣ a ∨ p ∣ a+1 := by
  by_contra! hn
  have hA := (masks a).1 ⟨gate_of_miss hm he (Nat.dvd_mul_right _ _) hn.1,
    gate_of_miss hm he (Nat.dvd_mul_left _ _) hn.2⟩
  have he' : T b*T a+2*(m:ℤ)^2=s^2 := by rw [mul_comm]; exact he
  have hB : weak (Nat.triangular b) := by
    apply (masks b).2
    by_cases h : p ∣ b
    · have hn' : ¬p ∣ b+1 := fun h' => hp.not_dvd_one ((Nat.dvd_add_right h).mp h')
      exact Or.inr (gate_of_miss hm he' (Nat.dvd_mul_left _ _) hn')
    · exact Or.inl (gate_of_miss hm he' (Nat.dvd_mul_right _ _) h)
  apply obstruction hA hB ho s.natAbs
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs]
  exact he

end TriangularPairs

/-! A large-prime obstruction for positive nonsquare shifts.
All arguments concern exactly the original equation, even for repeated indices. -/
open Arxiv.«2608.27697»
namespace TriangularPairs

theorem twice_odd_nonsquare {m : ℕ} (ho : Odd m) : ∀ s : ℤ, 2*(m:ℤ)^2 ≠ s^2 := by
  intro s h
  have hh : 2*m^2 = s.natAbs^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rwa [sq_abs]
  have hs : ∀ i : Fin 4, i.val^2%4 ≠ 2 := by decide
  have h2 : m ≡ 1 [MOD 2] := Nat.odd_iff.mp ho
  have he := (h2.pow 2).mul_left' 2
  have hr : s.natAbs ≡ s.natAbs %4 [MOD 4] := by unfold Nat.ModEq; simp
  rw [hh] at he
  exact hs ⟨s.natAbs%4,by omega⟩ ((hr.pow 2).symm.trans he)

theorem obstruction_bound {p m : ℕ} (hp : p.Prime) (ho : Odd m) (hm : Supported m p)
    (h : HasTriangularPair (2*(m:ℤ)^2)) :
    (p:ℤ)^2*(4*p-3) ≤ 32*(m:ℤ)^2 := by
  have hm0 : 0 < m := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨a,b,⟨ha,_,s,_,he⟩,hab,hc⟩ :=
    (fundamental (by positivity) (twice_odd_nonsquare ho)).mp h
  have hpa : p ≤ a+1 := by
    rcases hit hm ho hp he with h|h
    · exact (Nat.le_of_dvd ha h).trans (by omega)
    · exact Nat.le_of_dvd (by omega) h
  have h₁ : (p:ℤ) ≤ (a:ℤ)+1 := by omega
  have h₂ : (2*(p:ℤ)-1)^2 ≤ (2*(b:ℤ)+1)^2 := by
    have := hp.two_le
    exact pow_le_pow_left₀ (by omega) (by omega) 2
  have h₃ := mul_le_mul h₁ h₂ (sq_nonneg _) (by omega)
  have h₄ := mul_le_mul (show (p:ℤ)-1 ≤ a by omega) h₁ (by positivity) (by positivity)
  unfold cost at hc
  push_cast at hc
  linarith only [h₃,h₄,hc]

/-- If all odd prime divisors of u split, an arbitrary additional prime is
permitted as soon as it exceeds eight times the square of u. -/
theorem large_prime {p u : ℕ} (hp : p.Prime) (hu : Odd u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ u → Split q) (hl : 8*u^2 < p) :
    ¬HasTriangularPair (2*((p:ℤ)*u)^2) := by
  have h1 : 0 < u := by have := Nat.odd_iff.mp hu; omega
  have hp2 : 2 < p := by nlinarith
  have ho : Odd (p*u) := (hp.odd_of_ne_two (by omega)).mul hu
  have hm : Supported (p*u) p := by
    intro q hq _ hd hne
    exact hs q hq ((hq.dvd_mul.mp hd).resolve_left ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hne))
  rw [← Nat.cast_mul]
  intro h
  have hx := obstruction_bound hp ho hm h
  rw [Nat.cast_mul] at hx
  have hh : 8*(u:ℤ)^2 < p := by exact_mod_cast hl
  have ht := mul_lt_mul_of_pos_left (show 32*(u:ℤ)^2 < 4*p - 3 by omega)
    (show (0:ℤ) < (p:ℤ)^2 by positivity)
  linarith only [ht,hx]

theorem prime_exclusion {p : ℕ} (hp : p.Prime) (hl : 8 < p) :
    ¬ HasTriangularPair (2*(p:ℤ)^2) := by
  simpa using large_prime (p := p) (u := 1) hp (by decide)
    (fun _ hq hd => (hq.not_dvd_one hd).elim) (by simpa using hl)

end TriangularPairs

/-! Small-shift certificates and a classification of the shifts twice a prime square. -/
open Arxiv.«2608.27697»
namespace TriangularPairs

def testSq (m : ℕ) : Bool := (m.sqrt*m.sqrt == m)

theorem testSq_iff {m : ℕ} : testSq m = true ↔ ∃ t : ℕ, m=t^2 := by
  simp only [testSq, beq_iff_eq]
  exact ⟨fun h => ⟨_,by rw [sq]; exact h.symm⟩, fun ⟨t,h⟩ => by rw [h,sq,Nat.sqrt_eq]⟩

/-- Reduced nonnegative tests on indices 1,...,9. -/
def smallCheck (m : ℕ) : Bool :=
  (!(testSq m)) && (List.range 10).all fun a =>
    (List.range 10).all fun b =>
      !(decide (0 < a ∧ a ≤ b ∧ cost a b ≤ 16*m)) ||
        !(testSq (a.triangular*b.triangular+m))

theorem smallCheck_sound {m : ℕ} (hp : 0 < m) (hl : m ≤ 50) (hc : smallCheck m = true) :
    ¬ HasTriangularPair m := by
  unfold smallCheck at hc
  rw [Bool.and_eq_true] at hc
  have hns : ∀ s : ℤ, (m:ℤ) ≠ s^2 := by
    intro s he
    have hsq : testSq m = true := by
      apply testSq_iff.mpr
      refine ⟨s.natAbs, Int.ofNat_inj.mp ?_⟩
      push_cast
      rwa [sq_abs]
    have := hc.1
    simp [hsq] at this
  intro h
  obtain ⟨a,b,⟨ha,_,s,_,he⟩,hab,hbound⟩ := (fundamental (by omega) hns).mp h
  have hle : cost a b ≤ 16*m := by exact_mod_cast hbound
  have hb : b < 10 := by
    by_contra! hb
    have hsmall : 2 * 21^2 ≤ (a+1)*(2*b+1)^2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    unfold cost at hle
    omega
  have hA := List.all_eq_true.mp hc.2 a (List.mem_range.mpr (by omega))
  have hB := List.all_eq_true.mp hA b (List.mem_range.mpr hb)
  have hsq : testSq (a.triangular*b.triangular+m) = true := by
    apply testSq_iff.mpr
    refine ⟨s.natAbs, Int.ofNat_inj.mp ?_⟩
    push_cast
    rw [sq_abs]
    exact he
  simp [ha,hab,hle,hsq] at hB

theorem sporadics : ¬ HasTriangularPair 12 ∧ ¬ HasTriangularPair 17 ∧ ¬ HasTriangularPair 42 := by
  exact ⟨smallCheck_sound (m:=12) (by decide) (by decide) (by decide +kernel),
    smallCheck_sound (m:=17) (by decide) (by decide) (by decide +kernel),
    smallCheck_sound (m:=42) (by decide) (by decide) (by decide +kernel)⟩

theorem prime_classification (p : ℕ) (hp : p.Prime) :
    HasTriangularPair (2*(p:ℤ)^2) ↔ p=2 ∨ p=3 := by
  constructor
  · intro h
    by_cases h8 : 8 < p
    · exact (prime_exclusion hp h8 h).elim
    have hp' : ∀ j : Fin 9, j.val.Prime → j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=7 := by decide
    have he : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := hp' ⟨p,by omega⟩ hp
    rcases he with h|h|rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
    · exact (smallCheck_sound (m:=50) (by decide) le_rfl (by decide +kernel) h).elim
    · have hsup : Supported 7 11 := by
        intro q hq _ hd _
        have hq7 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hd
        rw [hq7]
        exact Or.inr rfl
      have := obstruction_bound (by decide : Nat.Prime 11) (by decide) hsup h
      norm_num at this
  · rintro (rfl|rfl)
    · exact ⟨1,1,3,by decide,by decide,by decide,by decide⟩
    · exact ⟨2,3,6,by decide,by decide,by decide,by decide⟩

end TriangularPairs

/-! The reduced ternary equation and its local coordinate certificates. -/

namespace TriangularPairs
open Arxiv.«2608.27697»

def xyz (x y z : ℤ) := x^2+y^2+z^2+2*x*y*z

def Reduced (n : ℤ) (a b c : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ Witness n a b ∧ Witness n a c ∧
    xyz (2*(a:ℤ)+1) (2*(b:ℤ)+1) (2*(c:ℤ)+1) = 1+64*n

/-- Minimal sum under a height cut: the mutation preserves the cut whenever
it decreases the larger index. -/
theorem bounded_triple {n : ℤ} (hn : 0 < n) (hns : ∀ s : ℤ, n ≠ s^2)
    {i j : ℕ} (hi : Witness n i j) :
    ∃ a b c, Reduced n a b c ∧ b ≤ max i j := by
  classical
  let P : ℕ → Prop := fun t => ∃ a b, a ≤ b ∧ b ≤ max i j ∧ Witness n a b ∧ a+b=t
  have hex : ∃ t, P t := by
    rcases le_total i j with hij|hij
    · exact ⟨_,i,j,hij,le_max_right _ _,hi,rfl⟩
    · exact ⟨_,j,i,hij,le_max_left _ _,hi.swap,rfl⟩
  obtain ⟨a,b,hab,hb,hw,ht⟩ := Nat.find_spec hex
  have ⟨ha,_,s,hs,he⟩ := hw
  let x := 2*(a:ℤ)+1
  let y := 2*(b:ℤ)+1
  obtain ⟨c,hc⟩ := fold_odd (2*(a:ℤ)*b+a+b-4*s)
  rw [show 2*(2*(a:ℤ)*b+a+b-4*s)+1=x*y-8*s by unfold x y; ring] at hc
  let t := T a*y-x*s
  have ht : T a*T c+n=t^2 := mutate he hc
  have hc0 : 0 < c := by
    by_contra! h0
    rw [show c=0 by omega, show T 0=0 from rfl, mul_zero, zero_add] at ht
    exact hns _ ht
  have ht0 : 0 < |t| := by
    have hx : 0 ≤ T a*T c := by unfold T; positivity
    exact abs_pos.mpr (fun h0 => by rw [h0] at ht; nlinarith)
  have hw' : Witness n a c := ⟨ha,hc0,|t|,ht0,by rwa [sq_abs]⟩
  have hbc : b ≤ c := by
    by_contra! hh
    have hc' : P (a+c) := by
      rcases le_total a c with h0|h0
      · exact ⟨a,c,h0,by omega,hw',rfl⟩
      · exact ⟨c,a,h0,by omega,hw'.swap,add_comm ..⟩
    have := Nat.find_min' hex hc'
    omega
  have hr : (x+1)*y ≤ 8*s := large_root ha hab hn hs he hbc hc
  have hy : 0 < y := by unfold y; omega
  rw [abs_of_neg (by linarith : x*y-8*s < 0)] at hc
  refine ⟨a,b,c,⟨hab,hbc,hw,hw',?_⟩,hb⟩
  change xyz x y (2*(c:ℤ)+1)=1+64*n
  rw [hc,xyz]
  have h' : (8*s)^2=(x^2-1)*(y^2-1)+64*n := markoff he
  linear_combination h'

theorem reduced_triple {n : ℤ} (hn : 0 < n) (hns : ∀ s : ℤ, n ≠ s^2)
    (h : HasTriangularPair n) : ∃ a b c, Reduced n a b c := by
  obtain ⟨a,b,s,ha,hb,hs,he⟩ := h
  obtain ⟨x,y,z,hr,_⟩ := bounded_triple hn hns (i:=a) (j:=b) ⟨ha,hb,s,hs,he⟩
  exact ⟨x,y,z,hr⟩

/-- Signed neighbor condition, periodic mod 32 for either sign. -/
def GateZ (x : ℤ) : Prop :=
  x%8=0 ∨ x%8=1 ∨ x%8=7 ∨ x%16=2 ∨ x%16=14 ∨ x%32=4 ∨ x%32=28

instance (x : ℤ) : Decidable (GateZ x) := by unfold GateZ; infer_instance

theorem cast_gate (x : ℕ) (h : gate x) : GateZ (x:ℤ) := by
  unfold gate at h
  unfold GateZ
  omega

def SignedOne (e : ℤ) : Prop := e = 1 ∨ e = -1

/-- X = twice the index plus one; pq is the neighbor divisible by p. -/
structure Slot (p a q : ℕ) (e : ℤ) : Prop where
  sign : SignedOne e
  pos : 0 < q
  encode : 2*(a:ℤ)+1 = 2*p*q+e
  next : GateZ ((p:ℤ)*q+e)

theorem slot {a b m p : ℕ} (hp : p.Prime) (hm : Supported m p) (ho : Odd m)
    (h : Witness (2*(m:ℤ)^2) a b) : ∃ q e, Slot p a q e := by
  obtain ⟨ha,_,s,_,he⟩ := h
  rcases hit hm ho hp he with hd|hd
  · have hx : ¬ p ∣ a+1 := fun h' => hp.not_dvd_one ((Nat.dvd_add_right hd).mp h')
    have hg := cast_gate _ (gate_of_miss hm he (Nat.dvd_mul_left _ _) hx)
    obtain ⟨q,rfl⟩ := hd
    push_cast at hg
    exact ⟨q,1,Or.inl rfl,Nat.pos_of_mul_pos_left ha,by push_cast; ring,hg⟩
  · have hx : ¬ p ∣ a := fun h' => hp.not_dvd_one ((Nat.dvd_add_right h').mp hd)
    have hg := cast_gate _ (gate_of_miss hm he (Nat.dvd_mul_right _ _) hx)
    obtain ⟨q,hq⟩ := hd
    have hq' : (a:ℤ)+1 = (p:ℤ)*q := by exact_mod_cast hq
    refine ⟨q,-1, Or.inr rfl,Nat.pos_of_mul_pos_left (show 0 < p*q by omega),?_,?_⟩
    · linarith
    · rwa [show (p:ℤ)*q + -1 = a by linarith]

theorem Slot.mono {p a b q r : ℕ} {e f : ℤ} (h : Slot p a q e) (h' : Slot p b r f)
    (hp : 2 ≤ p) (hab : a ≤ b) : q ≤ r := by
  by_contra! ht
  have hx : (p:ℤ)*(r+1) ≤ (p:ℤ)*q := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  rcases h.sign with he|he <;> rcases h'.sign with hf|hf <;>
    linarith [h.encode,h'.encode,show (2:ℤ) ≤ p by omega,show (a:ℤ) ≤ b by omega]

def offset (x y z e f g : ℤ) : ℤ :=
  x^2+y^2+z^2+2*(g*x*y+f*x*z+e*y*z)

/-- All offsets have negative sign product. This removes both the constant
and linear terms in p and exposes a cubic plus a small quadratic correction. -/
theorem expansion {p x y z e f g : ℤ} (hp : 5 ≤ p) (u : ℤ)
    (he : SignedOne e) (hf : SignedOne f) (hg : SignedOne g)
    (H : xyz (2*p*x+e) (2*p*y+f) (2*p*z+g) = 1+64*(2*(p*u)^2)) :
    e*f*g = -1 ∧ 32*u^2 = 4*p*(x*y*z)+offset x y z e f g := by
  have hsign : e*f*g = -1 := by
    have hd : p ∣ 2 + 2*(e*f*g) := by
      have he2 : e^2 = 1 := by rcases he with rfl|rfl <;> norm_num
      have hf2 : f^2 = 1 := by rcases hf with rfl|rfl <;> norm_num
      have hg2 : g^2 = 1 := by rcases hg with rfl|rfl <;> norm_num
      refine ⟨128*p*u^2-4*p*offset x y z e f g-16*p^2*x*y*z-
        4*(e*x+f*y+g*z+f*g*x+e*g*y+e*f*z),?_⟩
      unfold xyz at H
      unfold offset
      linear_combination H - he2 - hf2 - hg2
    have h4 : ¬ p ∣ 4 := by
      intro h
      have := Int.le_of_dvd (by decide : (0:ℤ)<4) h
      omega
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;>
      norm_num at hd ⊢ <;> contradiction
  refine ⟨hsign, ?_⟩
  apply mul_left_cancel₀ (show 4*p^2 ≠ 0 by positivity)
  unfold offset
  unfold xyz at H
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;>
    norm_num at hsign <;> linear_combination -H

end TriangularPairs

/-! A bounded residual table for the signed ternary normal form.
The entries are small integers, and the finite universal proof uses kernel reduction. -/
namespace TriangularPairs

def SmallOrSharp (k h : ℤ) : Prop :=
  ((k = 2 ∨ k = 14) ∧ (h=8 ∨ h=72 ∨ h=200)) ∨ (34 ≤ k ∧ 264 ≤ h)

def admissibleEntry (x y z p e f g : ℤ) : Prop :=
  let k := x*y*z
  let h := offset x y z e f g
  GateZ (p*x+e) → GateZ (p*y+f) → GateZ (p*z+g) →
  (4*p*k+h)%128 = 32 → (k%3 = 0 → h%3 = 2) →
    SmallOrSharp k h ∧
    (k=34 → h=264 → x=1 ∧ y=2 ∧ z=17 ∧ e= -1 ∧ f=1 ∧ g=1)

instance (x y z p e f g : ℤ) : Decidable (admissibleEntry x y z p e f g) := by
  unfold admissibleEntry SmallOrSharp
  infer_instance

def fourSigns (x y z p : ℤ) : Prop :=
  admissibleEntry x y z p (-1) (-1) (-1) ∧ admissibleEntry x y z p (-1) 1 1 ∧
  admissibleEntry x y z p 1 (-1) 1 ∧ admissibleEntry x y z p 1 1 (-1)

instance (x y z p : ℤ) : Decidable (fourSigns x y z p) := by
  unfold fourSigns
  infer_instance

set_option maxHeartbeats 4000000 in
theorem table :
    ∀ x : Fin 4, 0 < x.val → ∀ y : Fin 8, x.val ≤ y.val →
    ∀ z : Fin 60, y.val ≤ z.val → x.val*y.val*z.val < 60 →
    ∀ p : Fin 32, p.val%2=1 → fourSigns x.val y.val z.val p.val := by
  decide +kernel

theorem fourSigns.get {x y z p e f g : ℤ} (h : fourSigns x y z p)
    (he : SignedOne e) (hf : SignedOne f) (hg : SignedOne g) (hs : e*f*g = -1) :
    admissibleEntry x y z p e f g := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;>
    norm_num at hs <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2

/-- Only the residue of the prime modulo 32 is needed. -/
theorem gate_mod {p : ℕ} {x e : ℤ} (h : GateZ ((p:ℤ)*x+e)) :
    GateZ (((p%32:ℕ):ℤ)*x+e) := by
  have hh : (p:ℤ)*x+e=(((p%32:ℕ):ℤ)*x+e)+32*((p:ℤ)/32*x) := by
    rw [Int.natCast_mod]
    norm_num
    linear_combination x * (Int.emod_add_mul_ediv (p:ℤ) 32).symm
  unfold GateZ at h ⊢
  rw [hh] at h
  omega

theorem square32 {u : ℤ} (hu : u%2=1) : (32*u^2)%128=32 := by
  have h : 32*u^2 = 32+128*(u/2*(u/2)+u/2) := by
    have hs : u=2*(u/2)+1 := by omega
    linear_combination 32*(u+2*(u/2)+1) * hs
  rw [h]
  omega

theorem square3 {u : ℤ} (hu : u%3≠0) : (32*u^2)%3=2 := by
  rw [sq,Int.mul_emod,Int.mul_emod u u]
  rcases (show u%3=1 ∨ u%3=2 by omega) with h|h <;> rw [h] <;> decide

theorem table_lift {x y z p : ℕ} {u e f g : ℤ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hprod : x*y*z < 60)
    (hp : p%2=1) (hu : u%2=1) (hu3 : u%3≠0)
    (he : SignedOne e) (hf : SignedOne f) (hg : SignedOne g) (hs : e*f*g = -1)
    (h1 : GateZ ((p:ℤ)*x+e)) (h2 : GateZ ((p:ℤ)*y+f)) (h3 : GateZ ((p:ℤ)*z+g))
    (hr : 32*u^2=4*(p:ℤ)*(x*y*z : ℤ)+offset x y z e f g) :
    SmallOrSharp (x*y*z : ℤ) (offset x y z e f g) ∧
    ((x*y*z : ℤ)=34 → offset x y z e f g = 264 →
      (x:ℤ)=1 ∧ (y:ℤ)=2 ∧ (z:ℤ)=17 ∧ e= -1 ∧ f=1 ∧ g=1) := by
  have hx4 : x < 4 := by
    by_contra! h
    have : 4*4*4 ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
    omega
  have hy8 : y < 8 := by
    by_contra! h
    have : 1*8*8 ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul hx h) (by omega)
    omega
  have hz60 : z < 60 := by
    have : 1*1*z ≤ x*y*z := Nat.mul_le_mul_right z (Nat.mul_le_mul hx (by omega))
    omega
  have tab := table ⟨x,hx4⟩ hx ⟨y,hy8⟩ hxy ⟨z,hz60⟩ hyz hprod ⟨p%32,by omega⟩
    (by change p%32%2=1; omega)
  apply tab.get he hf hg hs (gate_mod h1) (gate_mod h2) (gate_mod h3)
  · let k : ℤ := x*y*z
    have hm : 4*(p:ℤ)*k = 4*((p%32:ℕ):ℤ)*k+128*((p:ℤ)/32*k) := by
      rw [Int.natCast_mod]
      norm_num
      linear_combination 4*k * (Int.emod_add_mul_ediv (p:ℤ) 32).symm
    change 32*u^2 = 4*(p:ℤ)*k + _ at hr
    rw [hm] at hr
    change (4*((p%32:ℕ):ℤ)*k+offset x y z e f g)%128 = 32
    have := square32 hu
    omega
  · intro hk
    let k : ℤ := x*y*z
    have hm : 4*(p:ℤ)*k = 3*(4*(p:ℤ)*(k/3)) := by
      have ha : k = 3*(k/3) := by change k%3=0 at hk; omega
      linear_combination 4*(p:ℤ)*ha
    change 32*u^2 = 4*(p:ℤ)*k + _ at hr
    rw [hm] at hr
    have := square3 hu3
    change offset x y z e f g % 3 = 2
    omega
end TriangularPairs

/-! A sharp separation between the exceptional prime and its split cofactor.
The equality case is an actual pair in the previously unobstructed class 8 mod 9. -/
open Arxiv.«2608.27697»
namespace TriangularPairs

theorem offset_lower {x y z e f g : ℤ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : SignedOne e) (hf : SignedOne f) (hg : SignedOne g) (hs : e*f*g = -1) :
    -4*(x*y*z) ≤ offset x y z e f g := by
  have h1 : 0 ≤ (x-1)*(y*z) := mul_nonneg (by omega) (mul_nonneg hy hz)
  have h2 := mul_nonneg hy hz
  have h3 := sq_nonneg (x+g*y+f*z)
  unfold offset
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;>
    norm_num at hs <;> linarith only [h1,h2,h3]

theorem exclude_square_offset {u p j d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : Split u) (hj : j=1 ∨ j=3 ∨ j=5) (hd : d=1 ∨ d=7)
    (h : 4*(u:ℤ)^2=d*(p:ℤ)+(j:ℤ)^2) : False := by
  have hj5 : j ≤ 5 := by omega
  have hu7 : 7 ≤ u := by
    unfold Split at hu
    by_contra! hl
    have h1 : u = 1 := by omega
    have hp' : (5:ℤ) ≤ p := by omega
    rcases hj with rfl|rfl|rfl <;> rcases hd with rfl|rfl <;> rw [h1] at h <;> norm_num at h <;> omega
  have hl : 2*u+5 < p := by
    have ha : (7:ℤ) ≤ u := by omega
    have hb : (d:ℤ)*p ≤ 7*p := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hc : (j:ℤ)^2 ≤ 5^2 := pow_le_pow_left₀ (by positivity) (by omega) 2
    have hi : 2*(u:ℤ)+5 < p := by nlinarith [sq_nonneg ((u:ℤ)-7)]
    omega
  have hdiv : p ∣ (2*u-j)*(2*u+j) := by
    refine ⟨d,Int.ofNat_inj.mp ?_⟩
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    linarith
  rcases hp.dvd_mul.mp hdiv with h₁|h₁
  · have := Nat.le_of_dvd (by omega) h₁
    omega
  · have := Nat.le_of_dvd (by omega) h₁
    omega

theorem residual_bound {x y z p u : ℕ} {e f g : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hu : Split u) (hu3 : ¬3 ∣ u)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (he : SignedOne e) (hf : SignedOne f) (hg : SignedOne g) (hs : e*f*g = -1)
    (h1 : GateZ ((p:ℤ)*x+e)) (h2 : GateZ ((p:ℤ)*y+f)) (h3 : GateZ ((p:ℤ)*z+g))
    (hr : 32*(u:ℤ)^2=4*(p:ℤ)*(x*y*z : ℤ)+offset x y z e f g)
    (h : 4*u^2 ≤ 17*p+33) :
    4*u^2 = 17*p+33 ∧ x=1 ∧ y=2 ∧ z=17 ∧ e= -1 ∧ f=1 ∧ g=1 := by
  have hl : 4*(u:ℤ)^2 ≤ 17*p+33 := by exact_mod_cast h
  have hp' : (5:ℤ) ≤ p := by omega
  have hk : x*y*z < 60 := by
    by_contra! h'
    have h60 : (60:ℤ) ≤ (x:ℤ)*y*z := by exact_mod_cast h'
    have hx' : 1 ≤ (x:ℤ) := by omega
    have ho := offset_lower hx' (y := (y:ℤ)) (z := (z:ℤ)) (by positivity) (by positivity) he hf hg hs
    have hz := mul_le_mul_of_nonneg_left h60 (by omega : 0 ≤ 4*(p:ℤ)-4)
    linarith only [ho,hz,hr,hl,hp']
  have hp2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hu2 : (u:ℤ)%2=1 := by unfold Split at hu; omega
  have ht : (u:ℤ)%3≠0 := by omega
  obtain ⟨hc,htight⟩ := table_lift hx hxy hyz hk hp2 hu2 ht he hf hg hs h1 h2 h3 hr
  rcases hc with hc|hc
  · exfalso
    rcases hc with ⟨hκ,hη⟩
    have hd : ∃ d : ℕ, (d=1 ∨ d=7) ∧ (x:ℤ)*y*z=2*d := by
      rcases hκ with hκ|hκ
      · exact ⟨1,Or.inl rfl,by omega⟩
      · exact ⟨7,Or.inr rfl,by omega⟩
    have hj : ∃ j : ℕ, (j=1 ∨ j=3 ∨ j=5) ∧ offset x y z e f g=8*(j:ℤ)^2 := by
      rcases hη with hη|hη|hη
      · exact ⟨1,Or.inl rfl,by norm_num; exact hη⟩
      · exact ⟨3,Or.inr (Or.inl rfl),by norm_num; exact hη⟩
      · exact ⟨5,Or.inr (Or.inr rfl),by norm_num; exact hη⟩
    obtain ⟨d,hd,hκ⟩ := hd
    obtain ⟨j,hj,hη⟩ := hj
    rw [hκ,hη] at hr
    exact exclude_square_offset hp hp5 hu hj hd (by linarith)
  · have hm := mul_le_mul_of_nonneg_left hc.1 (show 0 ≤ 4*(p:ℤ) by positivity)
    have hK : (x*y*z:ℤ)=34 := by
      apply le_antisymm _ hc.1
      by_contra! hgt
      have := mul_lt_mul_of_pos_left hgt (show 0 < 4*(p:ℤ) by positivity)
      linarith only [this,hc.2,hl,hr]
    have hH : offset x y z e f g = 264 := by linarith only [hm,hc.2,hl,hr]
    have hU : 4*(u:ℤ)^2 = 17*p+33 := by linarith only [hm,hc.2,hl,hr]
    refine ⟨by exact_mod_cast hU, ?_⟩
    exact_mod_cast htight hK hH

/-- On the low side of the threshold, even the entire reduced triple is forced. -/
theorem unique_reduced {a b c p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : Odd u)
    (hgood : ∀ q : ℕ, q.Prime → q ∣ u → Split q)
    (h : Reduced (2*((p:ℤ)*u)^2) a b c) (hlo : 4*u^2 ≤ 17*p+33) :
    4*u^2=17*p+33 ∧ a=p-1 ∧ b=2*p ∧ c=17*p := by
  have ho : Odd (p*u) := (hp.odd_of_ne_two (by omega)).mul hu
  have hs : Split u := split_of_primes u hu hgood
  have h3 : ¬3 ∣ u := fun hd => (show ¬Split 3 by unfold Split; decide) (hgood 3 (by decide) hd)
  have hm : Supported (p*u) p := by
    intro q hq _ hd hne
    exact hgood q hq ((hq.dvd_mul.mp hd).resolve_left ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hne))
  rw [← Nat.cast_mul] at h
  obtain ⟨hab,hbc,hw,hv,ht⟩ := h
  obtain ⟨x,e,hx⟩ := slot hp hm ho hw
  obtain ⟨y,f,hy⟩ := slot hp hm ho hw.swap
  obtain ⟨z,g,hz⟩ := slot hp hm ho hv.swap
  rw [hx.encode,hy.encode,hz.encode,Nat.cast_mul] at ht
  have he := expansion (p := (p:ℤ)) (by omega) u hx.sign hy.sign hz.sign ht
  obtain ⟨hu',rfl,rfl,rfl,rfl,rfl,rfl⟩ := residual_bound hp hp5 hs h3 hx.pos
    (hx.mono hy hp.two_le hab) (hy.mono hz hp.two_le hbc) hx.sign hy.sign hz.sign he.1
    hx.next hy.next hz.next he.2 hlo
  have hA := hx.encode
  have hB := hy.encode
  have hC := hz.encode
  norm_num at hA hB hC
  exact ⟨hu',by omega,by omega,by omega⟩

/-- Main strengthening. No implicit coprimality assumption is needed. -/
theorem sharp_obstruction {p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : Odd u)
    (hgood : ∀ q : ℕ, q.Prime → q ∣ u → Split q)
    (h : HasTriangularPair (2*((p:ℤ)*u)^2)) : 17*p+33 ≤ 4*u^2 := by
  have ho : Odd (p*u) := (hp.odd_of_ne_two (by omega)).mul hu
  have hns : ∀ s : ℤ, 2*((p:ℤ)*u)^2 ≠ s^2 := by
    rw [← Nat.cast_mul]
    exact twice_odd_nonsquare ho
  have hu0 : 0 < u := by have := Nat.odd_iff.mp hu; omega
  obtain ⟨a,b,c,hr⟩ := reduced_triple (by positivity) hns h
  by_contra! hlt
  exact hlt.ne (unique_reduced hp hp5 hu hgood hr hlt.le).1

/-- Match the threshold with an explicit solution for every equality instance. -/
theorem equality_witness {p u : ℕ} (hp : 2 ≤ p) (he : 4*u^2=17*p+33) :
    Witness (2*((p:ℤ)*u)^2) (p-1) (2*p) := by
  have h0 : (0:ℤ)<p := by omega
  have hx : 4*(u:ℤ)^2=17*p+33 := by exact_mod_cast he
  refine ⟨by omega,by omega,(p:ℤ)*(p+4),by positivity,?_⟩
  have ha := twoT (p-1)
  have hb := twoT (2*p)
  rw [Nat.cast_sub (by omega)] at ha
  push_cast at ha hb
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  linear_combination 2*T (2*p)*ha + (((p:ℤ)-1)*p)*hb + 2*(p:ℤ)^2*hx

theorem sharp_iff {p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : Odd u)
    (hgood : ∀ q : ℕ, q.Prime → q ∣ u → Split q) (hlo : 4*u^2 ≤ 17*p+33) :
    HasTriangularPair (2*((p:ℤ)*u)^2) ↔ 4*u^2=17*p+33 := by
  exact ⟨fun h => le_antisymm hlo (sharp_obstruction hp hp5 hu hgood h),
    fun he => (equality_witness hp.two_le he).pair⟩

/-- The threshold gives the exact least possible maximum index as well. -/
theorem first_height {p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : Odd u)
    (hgood : ∀ q : ℕ, q.Prime → q ∣ u → Split q) (he : 4*u^2=17*p+33) :
    IsLeast {h : ℕ | ∃ a b, Witness (2*((p:ℤ)*u)^2) a b ∧ max a b = h} (2*p) := by
  refine ⟨⟨_,_,equality_witness hp.two_le he, max_eq_right (by omega)⟩, ?_⟩
  rintro _ ⟨i,j,hw,rfl⟩
  have hu0 : 0 < u := by have := Nat.odd_iff.mp hu; omega
  have ho : Odd (p*u) := (hp.odd_of_ne_two (by omega)).mul hu
  have hns : ∀ s : ℤ, 2*((p:ℤ)*u)^2 ≠ s^2 := by
    rw [← Nat.cast_mul]
    exact twice_odd_nonsquare ho
  obtain ⟨a,b,c,hr,hb⟩ := bounded_triple (by positivity) hns hw
  rw [← (unique_reduced hp hp5 hu hgood hr he.le).2.2.1]
  exact hb

/-- Equality is attained in the same nontrivial class modulo nine. -/
theorem sharp_example :
    Nat.Prime 563 ∧ Odd (49:ℕ) ∧ (∀ q : ℕ, q.Prime → q ∣ 49 → Split q) ∧
    17*563+33 = 4*49^2 ∧ (1522085138:ℤ)%9=8 ∧
    (1522085138:ℤ) = 2*(563*49)^2 ∧ HasTriangularPair 1522085138 := by
  refine ⟨by decide +kernel, by decide, ?_, by decide, by decide, by decide, ?_⟩
  · intro q hq hd
    have hq7 := hq.dvd_of_dvd_pow (show q ∣ 7^2 from hd)
    rw [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hq7]
    exact Or.inr rfl
  · exact ⟨562,1126,319221,by decide,by decide,by decide,by decide +kernel⟩

end TriangularPairs

/-! The exact formal-conjectures assertion, deduced from an infinite family
with an inert prime parameter. No problem-file declaration is imported. -/

namespace Arxiv.«2608.27697»

/-- For every fixed split cofactor there is a reduced residue class of inert
primes putting the shift into 8 modulo 9. -/
theorem inert_residue {u : ℕ} (hu : ¬3 ∣ u) :
    ∃ i : ℕ, i.Coprime 72 ∧ i % 8 = 3 ∧ (i*u)%9=2 := by
  have h : ∀ v : Fin 9, v.val%3 ≠ 0 → ∃ i : Fin 72,
      i.val.Coprime 72 ∧ i.val % 8 = 3 ∧ (i.val*v.val)%9=2 := by
    decide +kernel
  obtain ⟨i,hi,h₁,h₂⟩ := h ⟨u%9,by omega⟩ (by change u%9%3≠0; omega)
  have hm : u ≡ u%9 [MOD 9] := by unfold Nat.ModEq; simp
  exact ⟨i.val,hi,h₁,(hm.mul_left i.val).trans (show i.val*(u%9) ≡ 2 [MOD 9] from h₂)⟩

/-- Infinitely many positive exceptions with any prescribed odd split cofactor.
The proof actually uses the sharp obstruction, not the split-only predecessor. -/
theorem inert_for_cofactor (u : ℕ) (hu : Odd u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ u → TriangularPairs.Split q) :
    {n : ℤ | n % 9 = 8 ∧ 0 < n ∧ ¬HasTriangularPair n ∧
      ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ jacobiSym 2 p = -1 ∧ n=2*((p:ℤ)*u)^2}.Infinite := by
  have hu0 : 0 < u := by have := Nat.odd_iff.mp hu; omega
  have hu3 : ¬3 ∣ u := fun hd =>
    (show ¬ TriangularPairs.Split 3 by unfold TriangularPairs.Split; decide) (hs 3 (by decide) hd)
  obtain ⟨i,hi,h8,h9⟩ := inert_residue hu3
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hpl,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (B.toNat+4*u^2+10) (by decide : (72:ℕ) ≠ 0) hi
  have hp0 := hp.pos
  have h8' : p%8=3 := Eq.trans (show p%8=i%8 from hmod.of_dvd (by decide : 8 ∣ 72)) h8
  have h9' : p*u ≡ 2 [MOD 9] :=
    ((hmod.of_dvd (by decide : 9 ∣ 72)).mul_right u).trans h9
  have hc : (2*(p*u)^2)%9=8 := (h9'.pow 2).mul_left 2
  have hf : (2*((p:ℤ)*u)^2)%9=8 := by exact_mod_cast hc
  have hj : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two (hp.odd_of_ne_two (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num [h8',show p%2=1 by omega]
  refine ⟨2*((p:ℤ)*u)^2, ⟨hf,by positivity,?_,p,hp,h8',hj,rfl⟩, ?_⟩
  · intro hex
    have := TriangularPairs.sharp_obstruction hp (by omega) hu hs hex
    omega
  · have hh : (p:ℤ) ≤ (p:ℤ)*u := le_mul_of_one_le_right (by positivity) (by omega)
    have hbp : B < (p:ℤ) := by omega
    nlinarith [show 1 ≤ (p:ℤ)*u by omega]

/-- All shifts here have a prime factor with quadratic character of 2 equal to −1.
The inert class 11 mod 72 keeps the parameter 2p² in the admissible class 8 mod 9. -/
theorem infinitely_many_inert_shifts :
    {n : ℤ | n % 9 = 8 ∧ 0 < n ∧ ¬HasTriangularPair n ∧
      ∃ p : ℕ, p.Prime ∧ p % 72 = 11 ∧ jacobiSym 2 p = -1 ∧ n=2*(p:ℤ)^2}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hpbound,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B.toNat+10)
    (show (72:ℕ) ≠ 0 by decide) (show Nat.Coprime 11 72 by decide)
  have hpos := hp.pos
  have hc : p%72=11 := hmod
  have h8 : p%8=3 := by omega
  have h9 : p ≡ 2 [MOD 9] := by unfold Nat.ModEq; omega
  have hs : (2*p^2)%9 = 8 := (h9.pow 2).mul_left 2
  have hcast : (2*(p:ℤ)^2)%9 = 8 := by exact_mod_cast hs
  have hj : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two (hp.odd_of_ne_two (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    have h2 : p%2=1 := by omega
    norm_num [h8,h2]
  refine ⟨2*(p:ℤ)^2, ⟨hcast, by positivity, TriangularPairs.prime_exclusion hp (by omega),
    p,hp,hc,hj,rfl⟩, ?_⟩
  have : B < (p:ℤ) := by omega
  nlinarith [show 1 ≤ (p:ℤ) by omega]

/--
**Sporadic values (Conjecture 12).** There are infinitely many integers
$n \not\equiv 2, 5 \pmod{9}$ for which no $D(n)$ pair of triangular numbers exists.
-/
theorem infinite_sporadic_no_triangular_pair :
    {n : ℤ | n % 9 ≠ 2 ∧ n % 9 ≠ 5 ∧ ¬ HasTriangularPair n}.Infinite := by
  have hun := inert_for_cofactor 1 (by decide) (fun _ hq hd => (hq.not_dvd_one hd).elim)
  refine Set.Infinite.mono ?_ hun
  rintro n ⟨h,_,hn,_⟩
  exact ⟨by omega,by omega,hn⟩

end Arxiv.«2608.27697»

/-! Non-vacuity and falsified neighboring universal claims. These are positive
kernel proofs of the negations, not just failed attempts to prove the mutations. -/
open Arxiv.«2608.27697»
namespace TriangularPairs

def Envelope (c d : ℕ) : Prop :=
  ∀ p u : ℕ, p.Prime → 5 ≤ p → Odd u → (∀ q : ℕ, q.Prime → q ∣ u → Split q) →
    HasTriangularPair (2*((p:ℤ)*u)^2) → c*p+d ≤ 4*u^2

theorem actual_envelope : Envelope 17 33 :=
  fun _ _ hp h5 hu hg h => sharp_obstruction hp h5 hu hg h

theorem no_stronger_envelope (c d : ℕ) (h : 4*49^2 < c*563+d) : ¬Envelope c d := by
  obtain ⟨hp,hu,hg,_,_,hn,hw⟩ := sharp_example
  intro he
  rw [hn] at hw
  exact h.not_ge (he _ _ hp (by decide) hu hg hw)

theorem coefficient_mutants : ¬Envelope 18 33 ∧ ¬Envelope 17 34 :=
  ⟨no_stronger_envelope _ _ (by decide), no_stronger_envelope _ _ (by decide)⟩

theorem boundary_height :
    IsLeast {h : ℕ | ∃ a b, Witness 1522085138 a b ∧ max a b = h} 1126 := by
  obtain ⟨hp,hu,hg,he,_,_,_⟩ := sharp_example
  exact first_height hp (by decide) hu hg he.symm

theorem drop_support_fails :
    ¬ (∀ p u : ℕ, p.Prime → 5 ≤ p → Odd u → (2*((p:ℤ)*u)^2)%9 = 8 →
      HasTriangularPair (2*((p:ℤ)*u)^2) → 17*p+33 ≤ 4*u^2) := by
  intro h
  have w : HasTriangularPair (2*((13:ℤ)*5)^2) :=
    ⟨4,34,120,by decide,by decide,by decide,by decide⟩
  exact (by decide : ¬(17*13+33 ≤ 4*5^2)) (h 13 5 (by decide) (by decide)
    (by decide) (by decide) w)

theorem allow_two_fails :
    ¬ (∀ p u : ℕ, p.Prime → 5 ≤ p → (∀ q : ℕ, q.Prime → q ∣ u → q=2 ∨ Split q) →
      (2*((p:ℤ)*u)^2)%9 = 8 → HasTriangularPair (2*((p:ℤ)*u)^2) → 17*p+33 ≤ 4*u^2) := by
  intro h
  have w : HasTriangularPair (2*((19:ℤ)*2)^2) :=
    ⟨1,7,54,by decide,by decide,by decide,by decide⟩
  have hv := h 19 2 (by decide) (by decide)
    (fun _ hq hd => Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)) (by decide) w
  norm_num at hv

theorem prime_threshold_mutant :
    ¬(∀ p : ℕ, p.Prime → 3 ≤ p → ¬ HasTriangularPair (2*(p:ℤ)^2)) :=
  fun h => h 3 (by decide) le_rfl ((prime_classification 3 (by decide)).mpr (Or.inr rfl))

theorem two_sides_of_eight :
    HasTriangularPair 8 ∧ HasTriangularPair 8450 ∧ ¬ HasTriangularPair 242 ∧
      (8:ℤ)%9=8 ∧ (8450:ℤ)%9=8 ∧ (242:ℤ)%9=8 := by
  exact ⟨⟨1,1,3,by decide,by decide,by decide,by decide⟩,
    ⟨4,34,120,by decide,by decide,by decide,by decide⟩,
    prime_exclusion (p:=11) (by decide) (by decide),by decide,by decide,by decide⟩

/-- Extending the positive nonsquare descent bound to every positive shift
is wrong: the fundamental box for n=1 is empty. -/
theorem nonsquare_required : HasTriangularPair 1 ∧
    ¬∃ a b : ℕ, Witness 1 a b ∧ a ≤ b ∧ (cost a b:ℤ) ≤ 16 := by
  refine ⟨⟨1,2,2,by decide,by decide,by decide,by decide⟩,?_⟩
  rintro ⟨a,b,⟨ha,_,_⟩,hab,hc⟩
  have : 2*3^2 ≤ (a+1)*(2*b+1)^2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  unfold cost at hc
  omega

end TriangularPairs

/-! Every positive nonsquare shift has a finite core and an explicit ascent.
The inverse of an ascent recovers the *other* endpoint. Here the edges are indexed
by the actual triangular indices, not by abstract solutions of a Pell equation. -/
namespace TriangularPairs

def squareRoot (n : ℤ) (a b : ℕ) : ℤ := Nat.sqrt (T a*T b+n).toNat

def hinge (a b : ℕ) : ℤ := 2*(a:ℤ)*b+a+b

def mirror (n : ℤ) (a b : ℕ) : ℤ := hinge a b - 4*squareRoot n a b

def rise (n : ℤ) (a b : ℕ) : ℕ := (hinge a b + 4*squareRoot n a b).toNat

theorem squareRoot_eq {n s : ℤ} {a b : ℕ} (hs : 0 < s) (h : T a*T b+n=s^2) :
    squareRoot n a b = s := by
  have eq : s^2=((s.toNat^2:ℕ):ℤ) := by rw [Nat.cast_pow,Int.toNat_of_nonneg hs.le]
  rw [squareRoot,h,eq,Int.toNat_natCast,sq,Nat.sqrt_eq,Int.toNat_of_nonneg hs.le]

theorem rise_comm (n : ℤ) (a b : ℕ) : rise n a b = rise n b a := by
  simp only [rise,hinge,squareRoot,mul_comm (T b) (T a)]
  congr 2
  ring

theorem rise_gt {n : ℤ} {a b : ℕ} (h : Witness n a b) :
    max a b < rise n a b := by
  obtain ⟨ha,hb,s,hs,he⟩ := h
  rw [rise,squareRoot_eq hs he,hinge]
  have : 0 ≤ 2*(a:ℤ)*b := by positivity
  omega

/-- The two new edges are genuine. Reflecting the first one gives exactly b. -/
theorem grow {n : ℤ} {a b : ℕ} (h : Witness n a b) :
    Witness n a (rise n a b) ∧ mirror n a (rise n a b) = b := by
  have hd := rise_gt h
  obtain ⟨ha,_,s,hs,he⟩ := h
  let d := rise n a b
  have ed : (d:ℤ) = 2*(a:ℤ)*b+a+b+4*s := by
    unfold d rise hinge
    rw [squareRoot_eq hs he,Int.toNat_of_nonneg (by positivity)]
  have eq : 2*(d:ℤ)+1 = |(2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*(-s)| := by
    rw [ed, mul_neg, sub_neg_eq_add, abs_of_pos (by positivity)]
    ring
  have ht := mutate (s := -s) (by rwa [neg_sq] : T a*T b+n=(-s)^2) eq
  have hp : 0 < T a*(2*(b:ℤ)+1)-(2*(a:ℤ)+1)*(-s) := by
    rw [mul_neg,sub_neg_eq_add]
    unfold T
    positivity
  refine ⟨⟨ha,by omega,_,hp,ht⟩,?_⟩
  change mirror n a d = b
  rw [mirror,squareRoot_eq hp ht,hinge,ed]
  linear_combination -2*(2*(b:ℤ)+1)*twoT a

theorem grow_both {n : ℤ} {a b : ℕ} (h : Witness n a b) :
    Witness n a (rise n a b) ∧ Witness n b (rise n a b) ∧
    mirror n a (rise n a b) = b ∧ mirror n b (rise n a b) = a := by
  have ha := grow h
  have hb := grow h.swap
  rw [rise_comm n b a] at hb
  exact ⟨ha.1,hb.1,ha.2,hb.2⟩

/-- A negative reflection closes a triangle, including its third edge. -/
structure Core (n : ℤ) (a b c : ℕ) : Prop where
  ab : Witness n a b
  ac : Witness n a c
  bc : Witness n b c
  sum : xyz (2*(a:ℤ)+1) (2*(b:ℤ)+1) (2*(c:ℤ)+1) = 1+64*n

theorem close {n : ℤ} {a b c : ℕ} (hn : 0 < n) (hns : ∀ r : ℤ, n ≠ r^2)
    (h : Witness n a b) (hm : mirror n a b = -(c:ℤ)-1) :
    Core n a b c := by
  obtain ⟨ha,hb,s,hs,he⟩ := h
  rw [mirror,hinge,squareRoot_eq hs he] at hm
  have he' : T b*T a+n=s^2 := by rw [mul_comm]; exact he
  have hc : 2*(c:ℤ)+1 = 8*s-(2*(a:ℤ)+1)*(2*(b:ℤ)+1) := by linear_combination 2*hm
  have hd : 2*(c:ℤ)+1 = |(2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*s| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hv := mutate he hd
  rw [mul_comm (2*(a:ℤ)+1) (2*b+1)] at hd
  have hw := mutate he' hd
  have build {i : ℕ} {t : ℤ} (hi : 0 < i) (ht : T i*T c+n=t^2) : Witness n i c := by
    have hc0 : 0 < c := by
      by_contra! hl
      rw [show c=0 by omega,show T 0=0 from rfl,mul_zero,zero_add] at ht
      exact hns _ ht
    have h0 : 0 ≤ T i*T c := by unfold T; positivity
    exact ⟨hi,hc0,|t|,abs_pos.mpr (by intro ht0; rw [ht0] at ht; nlinarith),by rwa [sq_abs]⟩
  refine ⟨⟨ha,hb,s,hs,he⟩,build ha hv,build hb hw,?_⟩
  rw [hc,xyz]
  linear_combination markoff he

theorem Core.sort {n : ℤ} {a b c : ℕ} (h : Core n a b c) (hab : a ≤ b) :
    Reduced n a b c ∨ Reduced n a c b ∨ Reduced n c a b := by
  rcases le_total b c with hbc|hcb
  · exact Or.inl ⟨hab,hbc,h.ab,h.ac,h.sum⟩
  rcases le_total a c with hac|hca
  · refine Or.inr (Or.inl ⟨hac,hcb,h.ac,h.ab,?_⟩)
    have hz := h.sum
    unfold xyz at hz ⊢
    linear_combination hz
  · refine Or.inr (Or.inr ⟨hca,hab,h.ac.swap,h.bc.swap,?_⟩)
    have hz := h.sum
    unfold xyz at hz ⊢
    linear_combination hz

theorem slope_pos {a b : ℕ} {n s : ℤ} (hab : a ≤ b) (hn : 0 < n) (hs : 0 < s)
    (he : T a*T b+n=s^2) : 0 < (2*(a:ℤ)+1)*s-T a*(2*(b:ℤ)+1) := by
  have ta : 0 ≤ T a := by unfold T; positivity
  have ht : T a ≤ T b := by
    have h := Nat.mul_le_mul hab (Nat.succ_le_succ hab)
    rw [← twice,← twice] at h
    unfold T
    omega
  have hpos : 0 < T a*(T b-T a)+n*(2*(a:ℤ)+1)^2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg ta (sub_nonneg.mpr ht)) (by positivity)
  have h : ((2*(a:ℤ)+1)*s)^2 - (T a*(2*(b:ℤ)+1))^2 =
      T a*(T b-T a)+n*(2*(a:ℤ)+1)^2 := by
    linear_combination -(2*(a:ℤ)+1)^2*he - T a*T b*eightT a + (T a)^2*eightT b
  by_contra! hle
  have hsq := pow_le_pow_left₀ (show 0 ≤ (2*(a:ℤ)+1)*s by positivity)
    (sub_nonpos.mp hle) 2
  linarith only [h,hpos,hsq]

/-- A nonnegative reflection has a strictly smaller parent. The missing zero
case is why this parametrization requires a nonsquare shift. -/
theorem parent {n : ℤ} {a b c : ℕ} (hn : 0 < n) (hns : ∀ r : ℤ, n ≠ r^2)
    (h : Witness n a b) (hab : a ≤ b) (hm : mirror n a b = c) :
    Witness n a c ∧ b = rise n a c ∧ max a c < b := by
  obtain ⟨ha,_,s,hs,he⟩ := h
  rw [mirror,hinge,squareRoot_eq hs he] at hm
  have hd : 2*(c:ℤ)+1 = |(2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*s| := by
    rw [show (2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*s=2*(c:ℤ)+1 by linear_combination 2*hm]
    exact (abs_of_pos (by positivity)).symm
  have ht := mutate he hd
  rw [← neg_sub,neg_sq] at ht
  have hp := slope_pos hab hn hs he
  have hc0 : 0 < c := by
    by_contra! hl
    rw [show c=0 by omega,show T 0=0 from rfl,mul_zero,zero_add] at ht
    exact hns _ ht
  have hw : Witness n a c := ⟨ha,hc0,_,hp,ht⟩
  have hr : b = rise n a c := by
    rw [rise,squareRoot_eq hp ht,hinge,← hm]
    have eq : 2*(a:ℤ)*(2*(a:ℤ)*b+a+b-4*s)+a+(2*(a:ℤ)*b+a+b-4*s)+
        4*((2*(a:ℤ)+1)*s-T a*(2*(b:ℤ)+1)) = b := by
      linear_combination -2*(2*(b:ℤ)+1)*twoT a
    rw [eq, Int.toNat_natCast]
  exact ⟨hw, hr, (rise_gt hw).trans_eq hr.symm⟩

theorem split_edge {n : ℤ} {a b : ℕ} (hn : 0 < n) (hns : ∀ r : ℤ, n ≠ r^2)
    (h : Witness n a b) (hab : a ≤ b) :
    (∃ c, Core n a b c ∧ mirror n a b = -(c:ℤ)-1) ∨
      (∃ c, Witness n a c ∧ b = rise n a c ∧ max a c < b ∧ mirror n a b = c) := by
  rcases le_or_gt 0 (mirror n a b) with hm|hm
  · have hmc : mirror n a b = ((mirror n a b).toNat:ℤ) := (Int.toNat_of_nonneg hm).symm
    obtain ⟨hw,hr,hl⟩ := parent hn hns h hab hmc
    exact Or.inr ⟨_,hw,hr,hl,hmc⟩
  · have hmc : mirror n a b = -(((-1-mirror n a b).toNat):ℤ)-1 := by omega
    exact Or.inl ⟨_, close hn hns h hmc,hmc⟩

/-- No two possible other endpoints give the same child. -/
theorem parent_unique {n : ℤ} {a c d : ℕ} (hc : Witness n a c) (hd : Witness n a d)
    (h : rise n a c = rise n a d) : c=d := by
  have h1 := (grow hc).2
  have h2 := (grow hd).2
  rw [h] at h1
  omega

end TriangularPairs

/-! On the sharp boundary, the graph of pairs has an exact address system:
one of the three edges of the unique core triangle, and a finite word of bits.
The head of the word is the most recent choice. -/
namespace TriangularPairs

theorem core_mirror {n : ℤ} {a b c : ℕ} (h : Witness n a b)
    (H : xyz (2*(a:ℤ)+1) (2*(b:ℤ)+1) (2*(c:ℤ)+1) = 1+64*n) :
    mirror n a b = -(c:ℤ)-1 := by
  obtain ⟨_,_,s,hs,he⟩ := h
  let x := 2*(a:ℤ)+1
  let y := 2*(b:ℤ)+1
  let z := 2*(c:ℤ)+1
  have ht : (8*s)^2=(x*y+z)^2 := by
    change xyz x y z=1+64*n at H
    have h' : (8*s)^2=(x^2-1)*(y^2-1)+64*n := markoff he
    unfold xyz at H
    linear_combination h' - H
  have hx : 0 < x*y+z := by unfold x y z; positivity
  have hl := (sq_eq_sq₀ (by positivity : 0 ≤ 8*s) hx.le).mp ht
  rw [mirror,hinge,squareRoot_eq hs he]
  unfold x y z at hl
  linarith only [hl]

abbrev Edge := ℕ × ℕ
def Proper (n : ℤ) (v : Edge) : Prop := v.1 < v.2 ∧ Witness n v.1 v.2

def child (n : ℤ) (t : Bool) (v : Edge) : Edge :=
  (if t then v.2 else v.1, rise n v.1 v.2)

def back (n : ℤ) (v : Edge) : Bool × Edge :=
  let b := (mirror n v.1 v.2).toNat
  (decide (b < v.1), min v.1 b, max v.1 b)

theorem child_facts {n : ℤ} {v : Edge} (hv : Proper n v) (t : Bool) :
    Proper n (child n t v) ∧ v.2 < (child n t v).2 ∧
    0 < mirror n (child n t v).1 (child n t v).2 ∧ back n (child n t v) = (t,v) := by
  obtain ⟨a,b⟩ := v
  obtain ⟨h,hw⟩ : a < b ∧ Witness n a b := hv
  obtain ⟨ha,hb,hc,hd⟩ := grow_both hw
  have h1 := rise_gt hw
  have ha0 := hw.1
  cases t
  · simp only [child,Proper,back,Bool.false_eq_true,↓reduceIte,hc,Int.toNat_natCast]
    exact ⟨⟨by omega,ha⟩,by omega,by omega,
      by simp [min_eq_left h.le,max_eq_right h.le,not_lt.mpr h.le]⟩
  · simp only [child,Proper,back,↓reduceIte,hd,Int.toNat_natCast]
    exact ⟨⟨by omega,hb⟩,by omega,by omega,
      by simp [min_eq_right h.le,max_eq_left h.le,h]⟩

def root3 (A B C : ℕ) (i : Fin 3) : Edge :=
  if i = 0 then (A,B) else if i = 1 then (A,C) else (B,C)

def walk3 (n : ℤ) (A B C : ℕ) (i : Fin 3) : List Bool → Edge
  | [] => root3 A B C i
  | t :: w => child n t (walk3 n A B C i w)

/-- A unique strict reduced triangle supplies the roots for all three trees. -/
structure Triad (n : ℤ) (A B C : ℕ) : Prop where
  pos : 0 < n
  nonsquare : ∀ s : ℤ, n ≠ s^2
  inc : A < B ∧ B < C
  seed_core : Core n A B C
  forced : ∀ {i j k}, Reduced n i j k → i=A ∧ j=B ∧ k=C

namespace Triad
variable {n : ℤ} {A B C : ℕ}

theorem seed_facts (H : Triad n A B C) (i : Fin 3) :
    Proper n (root3 A B C i) ∧ mirror n (root3 A B C i).1 (root3 A B C i).2 < 0 := by
  obtain ⟨hAB,hBC⟩ := H.inc
  have h := H.seed_core
  have he := h.sum
  have h1 := core_mirror h.ab he
  have h2 := core_mirror (c:=B) h.ac (by unfold xyz at he ⊢; linear_combination he)
  have h3 := core_mirror (c:=A) h.bc (by unfold xyz at he ⊢; linear_combination he)
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl|rfl|rfl
  · change Proper n (A,B) ∧ mirror n (A) (B) < 0
    exact ⟨⟨by change A < B; omega,h.ab⟩,by omega⟩
  · change Proper n (A,C) ∧ mirror n (A) (C) < 0
    exact ⟨⟨by change A < C; omega,h.ac⟩,by omega⟩
  · change Proper n (B,C) ∧ mirror n (B) (C) < 0
    exact ⟨⟨by change B < C; omega,h.bc⟩,by omega⟩

theorem valid (H : Triad n A B C) (i : Fin 3) (w : List Bool) :
    Proper n (walk3 n A B C i w) := by
  induction w with
  | nil => exact (H.seed_facts i).1
  | cons t _ ih => exact (child_facts ih t).1

theorem core_seed (H : Triad n A B C) {a b c : ℕ}
    (h : Core n a b c) (hab : a ≤ b) : ∃ i : Fin 3, root3 A B C i = (a,b) := by
  have hu {i j k : ℕ} (r : Reduced n i j k) : i=A ∧ j=B ∧ k=C := by
    exact H.forced r
  rcases h.sort hab with r|r|r
  · obtain ⟨rfl,rfl,_⟩ := hu r
    exact ⟨0,rfl⟩
  · obtain ⟨rfl,_,rfl⟩ := hu r
    exact ⟨1,rfl⟩
  · obtain ⟨_,rfl,rfl⟩ := hu r
    exact ⟨2,rfl⟩

theorem total (H : Triad n A B C) {a b : ℕ} (hab : a ≤ b) (hw : Witness n a b) :
    ∃ i w, walk3 n A B C i w = (a,b) := by
  induction b using Nat.strong_induction_on generalizing a
  next b ih =>
    rcases split_edge H.pos H.nonsquare hw hab with ⟨c,hc,_⟩|⟨c,hc,hr,hl,_⟩
    · obtain ⟨i,hi⟩ := H.core_seed hc hab
      exact ⟨i,[],hi⟩
    · rcases le_total a c with h|h
      · obtain ⟨i,w,e⟩ := ih c (by omega) h hc
        refine ⟨i,false::w,?_⟩
        rw [walk3,e,hr]
        rfl
      · obtain ⟨i,w,e⟩ := ih a (by omega) h hc.swap
        refine ⟨i,true::w,?_⟩
        rw [walk3,e,hr,rise_comm n a c]
        rfl

theorem unique (H : Triad n A B C) {i j : Fin 3} {w z : List Bool}
    (h : walk3 n A B C i w = walk3 n A B C j z) : i=j ∧ w=z := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil =>
      obtain ⟨hAB,hBC⟩ := H.inc
      refine ⟨?_,rfl⟩
      simp only [walk3,root3] at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
    | cons t z =>
      have he := (H.seed_facts i).2
      have hpos := (child_facts (H.valid j z) t).2.2.1
      rw [walk3,walk3] at h
      rw [h] at he
      omega
  | cons t w ih =>
    cases z with
    | nil =>
      have he := (H.seed_facts j).2
      have hpos := (child_facts (H.valid i w) t).2.2.1
      rw [walk3,walk3] at h
      rw [h] at hpos
      omega
    | cons t' z =>
      rw [walk3,walk3] at h
      have e := congrArg (back n) h
      rw [(child_facts (H.valid i w) t).2.2.2,(child_facts (H.valid j z) t').2.2.2] at e
      obtain ⟨rfl,he⟩ := Prod.mk.inj e
      obtain ⟨rfl,rfl⟩ := ih he
      exact ⟨rfl,rfl⟩

/-- No start edge or branch ambiguity, including at the three root3 A B Cairs. -/
theorem address (H : Triad n A B C) (a b : ℕ) :
    (a ≤ b ∧ Witness n a b) ↔ ∃! iw : Fin 3 × List Bool, walk3 n A B C iw.1 iw.2 = (a,b) := by
  constructor
  · rintro ⟨hab,hw⟩
    obtain ⟨i,w,he⟩ := H.total hab hw
    refine ⟨(i,w),he,?_⟩
    rintro ⟨j,z⟩ hz
    have hu := H.unique (hz.trans he.symm)
    exact Prod.ext hu.1 hu.2
  · rintro ⟨⟨i,w⟩,he,_⟩
    have hv := H.valid i w
    change walk3 n A B C i w = (a,b) at he
    rw [he] at hv
    exact ⟨hv.1.le,hv.2⟩

end Triad

abbrev seed (p : ℕ) := root3 (p-1) (2*p) (17*p)
abbrev decode (n : ℤ) (p : ℕ) := walk3 n (p-1) (2*p) (17*p)

/-- Exactly the assumptions at equality. -/
structure Boundary (n : ℤ) (p u : ℕ) : Prop where
  prime : p.Prime
  lower : 5 ≤ p
  odd : Odd u
  support : ∀ q : ℕ, q.Prime → q ∣ u → Split q
  tight : 4*u^2=17*p+33
  value : n=2*((p:ℤ)*u)^2

namespace Boundary
variable {n : ℤ} {p u : ℕ}

theorem pos (H : Boundary n p u) : 0 < n := by
  have hu : 0 < u := by have := Nat.odd_iff.mp H.odd; omega
  have hp := H.prime.pos
  rw [H.value]
  positivity

theorem nonsquare (H : Boundary n p u) : ∀ s : ℤ, n ≠ s^2 := by
  rw [H.value,← Nat.cast_mul]
  exact twice_odd_nonsquare ((H.prime.odd_of_ne_two (by have := H.lower; omega)).mul H.odd)

theorem seed_core (H : Boundary n p u) : Core n (p-1) (2*p) (17*p) := by
  have hw := equality_witness H.prime.two_le H.tight
  rw [← H.value] at hw
  apply close H.pos H.nonsquare hw
  have hp := H.lower
  have ht : 4*(u:ℤ)^2=17*p+33 := by exact_mod_cast H.tight
  apply core_mirror hw
  rw [H.value,xyz,Nat.cast_sub (by omega)]
  push_cast
  linear_combination -32*(p:ℤ)^2*ht

theorem triad (H : Boundary n p u) : Triad n (p-1) (2*p) (17*p) := by
  have hp := H.lower
  refine ⟨H.pos,H.nonsquare,by omega,H.seed_core,?_⟩
  intro i j k r
  rw [H.value] at r
  exact (unique_reduced H.prime H.lower H.odd H.support r H.tight.le).2

theorem address (H : Boundary n p u) (a b : ℕ) :
    (a ≤ b ∧ Witness n a b) ↔ ∃! iw : Fin 3 × List Bool, decode n p iw.1 iw.2 = (a,b) :=
  H.triad.address a b

end Boundary
end TriangularPairs

/-! An exact jump in the height spectrum: three edges, an empty interval, then a twin birth. -/
namespace TriangularPairs

theorem rise_of_core {n : ℤ} {a b c : ℕ} (h : Witness n a b)
    (H : xyz (2*(a:ℤ)+1) (2*(b:ℤ)+1) (2*(c:ℤ)+1) = 1+64*n) :
    rise n a b = 4*a*b+2*a+2*b+c+1 := by
  have hm := core_mirror h H
  unfold mirror hinge at hm
  have he : hinge a b + 4*squareRoot n a b = ((4*a*b+2*a+2*b+c+1:ℕ):ℤ) := by
    unfold hinge
    push_cast
    linarith only [hm]
  rw [rise,he,Int.toNat_natCast]

def nextHeight (A B C : ℕ) := 4*A*B+2*A+2*B+C+1

namespace Triad
variable {n : ℤ} {A B C : ℕ}

theorem jumps (H : Triad n A B C) :
    C < nextHeight A B C ∧ rise n A B = nextHeight A B C ∧
    nextHeight A B C < rise n A C ∧ nextHeight A B C < rise n B C := by
  obtain ⟨hAB,hBC⟩ := H.inc
  have h := H.seed_core
  have he := h.sum
  rw [rise_of_core h.ab he,
    rise_of_core (c:=B) h.ac (by unfold xyz at he ⊢; linear_combination he),
    rise_of_core (c:=A) h.bc (by unfold xyz at he ⊢; linear_combination he)]
  unfold nextHeight
  have hlt : 4*A*B ≤ 4*A*C := Nat.mul_le_mul_left _ hBC.le
  have hle : 4*A*C ≤ 4*B*C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAB.le)
  omega

theorem born (H : Triad n A B C) (i : Fin 3) (t : Bool) (w : List Bool) :
    nextHeight A B C ≤ (walk3 n A B C i (t::w)).2 ∧
    ((walk3 n A B C i (t::w)).2 = nextHeight A B C → i=0 ∧ w=[]) := by
  induction w generalizing t with
  | nil =>
    obtain ⟨_,e,ha,hb⟩ := H.jumps
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with rfl|rfl|rfl
    · change nextHeight A B C ≤ rise n (A) (B) ∧ (rise n (A) (B) = nextHeight A B C → _)
      exact ⟨e.ge,fun _ => ⟨rfl,rfl⟩⟩
    · change nextHeight A B C ≤ rise n (A) (C) ∧ (rise n (A) (C) = nextHeight A B C → _)
      exact ⟨ha.le,fun h => (ha.ne h.symm).elim⟩
    · change nextHeight A B C ≤ rise n (B) (C) ∧ (rise n (B) (C) = nextHeight A B C → _)
      exact ⟨hb.le,fun h => (hb.ne h.symm).elim⟩
  | cons r w ih =>
    have ht : nextHeight A B C < (walk3 n A B C i (t::r::w)).2 :=
      (ih r).1.trans_lt (child_facts (H.valid i (r::w)) t).2.1
    exact ⟨ht.le,fun e => (ht.ne e.symm).elim⟩

/-- Complete low-height census for any unique strict core. -/
theorem first_five (H : Triad n A B C) (a b : ℕ) :
    (a ≤ b ∧ Witness n a b ∧ b ≤ nextHeight A B C) ↔
    (a=A ∧ b=B) ∨ (a=A ∧ b=C) ∨ (a=B ∧ b=C) ∨
      (a=A ∧ b=nextHeight A B C) ∨ (a=B ∧ b=nextHeight A B C) := by
  obtain ⟨hgap,he,_,_⟩ := H.jumps
  obtain ⟨hAB,hBC⟩ := H.inc
  constructor
  · rintro ⟨hab,hw,hb⟩
    obtain ⟨i,w,e⟩ := H.total hab hw
    cases w with
    | nil =>
      simp only [walk3,root3] at e
      split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
    | cons t w =>
      have hl : (walk3 n A B C i (t::w)).2 ≤ nextHeight A B C := by rw [e];exact hb
      have hf := H.born i t w
      obtain ⟨rfl,rfl⟩ := hf.2 (le_antisymm hl hf.1)
      cases t
      · change (A,rise n (A) (B)) = (a,b) at e
        rw [he] at e
        exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.inj e.symm))))
      · change (B,rise n (A) (B)) = (a,b) at e
        rw [he] at e
        exact Or.inr (Or.inr (Or.inr (Or.inr (Prod.mk.inj e.symm))))
  · have h := H.seed_core
    have h0 := grow_both h.ab
    rw [he] at h0
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨by omega,h.ab,by omega⟩
    · exact ⟨by omega,h.ac,by omega⟩
    · exact ⟨by omega,h.bc,by omega⟩
    · exact ⟨by omega,h0.1,le_rfl⟩
    · exact ⟨by omega,h0.2.1,le_rfl⟩

end Triad

def jump (p : ℕ) := 8*p^2+15*p-1

namespace Boundary
variable {n : ℤ} {p u : ℕ}

theorem first_five (H : Boundary n p u) (a b : ℕ) :
    (a ≤ b ∧ Witness n a b ∧ b ≤ jump p) ↔
    (a=p-1 ∧ b=2*p) ∨ (a=p-1 ∧ b=17*p) ∨ (a=2*p ∧ b=17*p) ∨
      (a=p-1 ∧ b=jump p) ∨ (a=2*p ∧ b=jump p) := by
  have hp := H.lower
  have he : jump p = nextHeight (p-1) (2*p) (17*p) := by
    have eq : (p-1)*p+p=p^2 := by
      rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (by nlinarith),sq]
    unfold jump nextHeight
    rw [show 4*(p-1)*(2*p)=8*((p-1)*p) by ring]
    omega
  rw [he]
  exact H.triad.first_five a b

end Boundary

theorem attained : Boundary 1522085138 563 49 := by
  obtain ⟨hp,hu,hg,he,_,hn,_⟩ := sharp_example
  exact ⟨hp,by decide,hu,hg,he.symm,hn⟩

theorem concrete_gap (a b : ℕ) :
    (a ≤ b ∧ Witness 1522085138 a b ∧ b ≤ 2544196) ↔
    (a=562 ∧ b=1126) ∨ (a=562 ∧ b=9571) ∨ (a=1126 ∧ b=9571) ∨
      (a=562 ∧ b=2544196) ∨ (a=1126 ∧ b=2544196) :=
  attained.first_five a b

end TriangularPairs

/-! Complete local classification. A rational section takes care of all primes
except 3 simultaneously. The remaining prime requires only four starting pairs
and a division-free lift. -/
namespace TriangularPairs

/-- Unbounded positive, strictly ordered representatives, even when n is negative. -/
def Everywhere (n : ℤ) : Prop :=
  ∀ m H : ℕ, 0 < m → ∃ a b : ℕ, ∃ s : ℤ,
    H < a ∧ a < b ∧ (H:ℤ) < s ∧ T a*T b+n ≡ s^2 [ZMOD (m:ℤ)]

def quad (n a b s : ℤ) := a*(a+1)*b*(b+1)+4*n-4*s^2

theorem quad_respects {a b s x y z d : ℤ} (n : ℤ)
    (ha : a ≡ x [ZMOD d]) (hb : b ≡ y [ZMOD d]) (hs : s ≡ z [ZMOD d]) :
    quad n a b s ≡ quad n x y z [ZMOD d] := by
  exact (((((ha.mul (ha.add_right 1)).mul hb).mul (hb.add_right 1)).add_right (4*n))).sub
    ((hs.pow 2).mul_left 4)

theorem selector_div {t : ℕ} (ht : ¬3 ∣ t) : 3 ∣ 1-(t:ℤ)^2 := by
  have h3 : (t:ℤ)%3=1 ∨ (t:ℤ)%3=2 := by omega
  rw [Int.dvd_iff_emod_eq_zero,sq,Int.sub_emod,Int.mul_emod]
  rcases h3 with h|h <;> rw [h] <;> decide

/-- The rational point (1/3,9n−1,3n), without a field or inverse.
The congruence 3a=1 is soluble away from 3, even for powers of two. -/
theorem section_point (n : ℤ) {t : ℕ} (ht : ¬3 ∣ t) :
    ∃ a : ℤ, quad n a (9*n-1) (3*n) ≡ 0 [ZMOD (t:ℤ)] := by
  obtain ⟨a,ha⟩ := selector_div ht
  refine ⟨a,Int.modEq_zero_iff_dvd.mpr ⟨(t:ℤ)*(-(3*a+4)*n*(9*n-1)),?_⟩⟩
  unfold quad
  linear_combination -(3*a+4)*n*(9*n-1)*ha

/-- One lift: a square root of a unit g≡1 mod 3 mod 3^k is corrected by x(x²−g). -/
theorem lift_unit {g : ℤ} (hg : g%3=1) (k : ℕ) :
    ∃ x : ℤ, x%3=1 ∧ (3:ℤ)^k ∣ x^2-g := by
  induction k with
  | zero => exact ⟨1,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hd⟩ := ih
    have h0 : (x^2-g)%3=0 := by
      rw [Int.sub_emod,sq,Int.mul_emod,hx,hg];rfl
    have hm : 3 ∣ 1+2*x^2+x^2*(x^2-g) := by
      have h1 : x^2%3=1 := by rw [sq,Int.mul_emod,hx];rfl
      rw [Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.add_emod 1,Int.mul_emod 2,
        Int.mul_emod (x^2),h1,h0]
      rfl
    refine ⟨x+x*(x^2-g),?_,?_⟩
    · rw [Int.add_emod,Int.mul_emod,hx,h0];rfl
    · rw [pow_succ,show (x+x*(x^2-g))^2-g=(x^2-g)*(1+2*x^2+x^2*(x^2-g)) by ring]
      exact mul_dvd_mul hd hm

theorem lifted {n a b v : ℤ} (hv : a*(a+1)*b*(b+1) = 4*v)
    (hr : (v+n)%3=1 ∨ (v+n)%27=9) (k : ℕ) :
    ∃ s, quad n a b s ≡ 0 [ZMOD (3:ℤ)^k] := by
  rcases hr with h|h
  · obtain ⟨s,_,t,ht⟩ := lift_unit h k
    refine ⟨s,Int.modEq_zero_iff_dvd.mpr ⟨-4*t,?_⟩⟩
    unfold quad
    linear_combination hv-4*ht
  · have hh : ((v+n)/9)%3=1 := by omega
    have he : v+n=9*((v+n)/9) := by omega
    obtain ⟨s,_,t,ht⟩ := lift_unit hh k
    refine ⟨3*s,Int.modEq_zero_iff_dvd.mpr ⟨-36*t,?_⟩⟩
    unfold quad
    linear_combination hv+4*he-36*ht

theorem three_point {n : ℤ} (h2 : n%9 ≠ 2) (h5 : n%9 ≠ 5) (k : ℕ) :
    ∃ a b s, quad n a b s ≡ 0 [ZMOD (3:ℤ)^k] := by
  have cases : (0+n)%3=1 ∨ ((1+n)%3=1 ∨ (1+n)%27=9) ∨
      (10+n)%27=9 ∨ (100+n)%27=9 := by omega
  rcases cases with h|h|h|h
  · exact ⟨0,1,lifted (v:=0) (by decide) (.inl h) k⟩
  · exact ⟨1,1,lifted (v:=1) (by decide) h k⟩
  · exact ⟨4,1,lifted (v:=10) (by decide) (.inr h) k⟩
  · exact ⟨4,4,lifted (v:=100) (by decide) (.inr h) k⟩

/-- Two simultaneous congruences with an explicit selector; (1−t²)^k is 0 mod
3^k and 1 mod t. No primality hypothesis on t. -/
theorem patch {t : ℕ} (ht : ¬3 ∣ t) (k : ℕ) (r u : ℤ) :
    ∃ z : ℤ, z ≡ r [ZMOD (3:ℤ)^k] ∧ z ≡ u [ZMOD (t:ℤ)] := by
  have hd := selector_div ht
  have hm : 1-(t:ℤ)^2 ≡ 1 [ZMOD (t:ℤ)] := Int.modEq_of_dvd ⟨t,by ring⟩
  have hc := hm.pow k
  rw [one_pow] at hc
  refine ⟨r+(1-(t:ℤ)^2)^k*(u-r),?_,?_⟩
  · have h : (1-(t:ℤ)^2)^k ≡ 0 [ZMOD (3:ℤ)^k] :=
      Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd hd k)
    simpa only [zero_mul,add_zero] using (h.mul_right (u-r)).add_left r
  · simpa only [one_mul,add_sub_cancel] using (hc.mul_right (u-r)).add_left r

theorem quad_solution {n : ℤ} (h2 : n%9 ≠ 2) (h5 : n%9 ≠ 5) {d : ℕ} (hd : 0 < d) :
    ∃ a b s, quad n a b s ≡ 0 [ZMOD (d:ℤ)] := by
  obtain ⟨k,t,ht,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 3 (by decide)
  obtain ⟨a,b,s,h⟩ := three_point h2 h5 k
  obtain ⟨u,hu⟩ := section_point n ht
  obtain ⟨x,hx,hx'⟩ := patch ht k a u
  obtain ⟨y,hy,hy'⟩ := patch ht k b (9*n-1)
  obtain ⟨z,hz,hz'⟩ := patch ht k s (3*n)
  have hc : ((3:ℤ)^k).natAbs.Coprime (t:ℤ).natAbs := by
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3) |>.mpr ht).pow_left _
  refine ⟨x,y,z,?_⟩
  push_cast
  exact (Int.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨(quad_respects n hx hy hz).trans h,(quad_respects n hx' hy' hz').trans hu⟩

theorem large_rep {d : ℤ} (hd : 0 < d) (x : ℤ) (H : ℕ) :
    ∃ a : ℕ, H<a ∧ (a:ℤ) ≡ x [ZMOD d] := by
  let z := x%d+d*((H:ℤ)+1)
  have hl : (H:ℤ) < z := by
    unfold z
    nlinarith [Int.emod_nonneg x hd.ne']
  refine ⟨z.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  refine Int.modEq_of_dvd ⟨x/d-((H:ℤ)+1),?_⟩
  unfold z
  linear_combination -(Int.emod_add_mul_ediv x d)

theorem everywhere {n : ℤ} (h2 : n%9 ≠ 2) (h5 : n%9 ≠ 5) : Everywhere n := by
  intro m H hm
  obtain ⟨x,y,z,h⟩ := quad_solution h2 h5 (show 0 < 4*m by omega)
  push_cast at h
  have hd : 0 < 4*(m:ℤ) := by omega
  obtain ⟨a,ha,hx⟩ := large_rep hd x H
  obtain ⟨b,hb,hy⟩ := large_rep hd y a
  obtain ⟨s,hs,hz⟩ := large_rep hd z H
  refine ⟨a,b,s,ha,hb,by omega,?_⟩
  obtain ⟨t,ht⟩ := Int.modEq_zero_iff_dvd.mp ((quad_respects n hx hy hz).trans h)
  refine Int.modEq_of_dvd ⟨-t,?_⟩
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  unfold quad at ht
  linear_combination -ht - 2*T b * twoT a - ((a:ℤ)*(a+1))*twoT b

end TriangularPairs

/-! Every missing global pair in the admissible classes survives every simultaneous
congruence test. Conversely 9 detects all locally forbidden classes. -/
namespace TriangularPairs
open Arxiv.«2608.27697»

theorem square_nine (x : ℤ) :
    x^2%9=0 ∨ x^2%9=1 ∨ x^2%9=4 ∨ x^2%9=7 := by
  have h : ∀ i : Fin 9, (i.val:ℤ)^2%9=0 ∨ (i.val:ℤ)^2%9=1 ∨
      (i.val:ℤ)^2%9=4 ∨ (i.val:ℤ)^2%9=7 := by decide +kernel
  have h1 := h ⟨(x%9).toNat,by omega⟩
  have he : x^2 ≡ (((x%9).toNat:ℕ):ℤ)^2 [ZMOD 9] := by
    apply Int.ModEq.pow
    unfold Int.ModEq
    omega
  unfold Int.ModEq at he
  change (((x%9).toNat:ℕ):ℤ)^2%9=0 ∨ (((x%9).toNat:ℕ):ℤ)^2%9=1 ∨
    (((x%9).toNat:ℕ):ℤ)^2%9=4 ∨ (((x%9).toNat:ℕ):ℤ)^2%9=7 at h1
  rwa [he]

theorem triangle_nine (a : ℕ) :
    T a%9=0 ∨ T a%9=1 ∨ T a%9=3 ∨ T a%9=6 := by
  have h := square_nine (2*(a:ℤ)+1)
  rw [← eightT] at h
  omega

theorem nine_necessary {n s : ℤ} {a b : ℕ} (h : T a*T b+n ≡ s^2 [ZMOD 9]) :
    n%9≠2 ∧ n%9≠5 := by
  have hm : (T a*T b)%9=0 ∨ (T a*T b)%9=1 ∨ (T a*T b)%9=3 ∨ (T a*T b)%9=6 := by
    rw [Int.mul_emod]
    rcases triangle_nine a with h|h|h|h <;> rcases triangle_nine b with g|g|g|g <;>
      rw [h,g] <;> decide
  unfold Int.ModEq at h
  have hs := square_nine s
  omega

theorem local_iff (n : ℤ) : Everywhere n ↔ n%9 ≠ 2 ∧ n%9 ≠ 5 := by
  refine ⟨fun h => ?_,fun h => everywhere h.1 h.2⟩
  obtain ⟨a,b,s,_,_,_,he⟩ := h 9 0 (by decide)
  exact nine_necessary he

theorem local_global_gap (u : ℕ) (hu : Odd u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ u → Split q) :
    {n : ℤ | 0<n ∧ n%9=8 ∧ Everywhere n ∧ ¬ HasTriangularPair n ∧
      ∃ p : ℕ, p.Prime ∧ jacobiSym 2 p = -1 ∧ n=2*((p:ℤ)*u)^2}.Infinite := by
  refine Set.Infinite.mono ?_ (inert_for_cofactor u hu hs)
  rintro n ⟨h8,hpos,hn,p,hp,_,hj,he⟩
  exact ⟨hpos,h8,(local_iff n).mpr (by omega),hn,p,hp,hj,he⟩

/-- Every finite nonzero modulus and arbitrary height pass at 242. Even
dropping the distinctness requirement globally cannot produce an integral pair. -/
theorem concrete_failure : Everywhere 242 ∧ ¬ HasTriangularPair 242 :=
  ⟨(local_iff _).mpr (by decide),prime_exclusion (p:=11) (by decide) (by decide)⟩

theorem local_controls : ¬Everywhere 2 ∧ ¬Everywhere 5 ∧ Everywhere 8 ∧
    Everywhere 1522085138 ∧ HasTriangularPair 1522085138 := by
  rw [local_iff,local_iff,local_iff,local_iff]
  exact ⟨by decide,by decide,by decide,by decide,attained.seed_core.ab.pair⟩

end TriangularPairs

/-! A second table preserves the full coordinates, not just the support bound.
When 3 divides neither u nor p, the mod-3 filter becomes an equivalence. -/
namespace TriangularPairs

def AtSlot (x y z e f g : ℤ) (i j k : ℤ) :=
  x=i ∧ y=j ∧ z=k ∧ e=1 ∧ f=1 ∧ g= -1

def Configurations (x y z e f g : ℤ) :=
  (x=1 ∧ y=2 ∧ z=7 ∧ e=1 ∧ f= -1 ∧ g=1) ∨
  (x=1 ∧ y=2 ∧ z=17 ∧ e= -1 ∧ f=1 ∧ g=1) ∨
  (x=1 ∧ y=2 ∧ z=31 ∧ e=1 ∧ f= -1 ∧ g=1) ∨
  (x=1 ∧ y=2 ∧ z=41 ∧ e= -1 ∧ f=1 ∧ g=1) ∨
  AtSlot x y z e f g 1 7 14

def RayFilter (k h : ℤ) :=
  (k%3=0 ↔ h%3=2) ∧ (k%5=0 → h%5≠4) ∧
    (158 ≤ k → 44*(k-158)+h < 6408) ∧ (k=238 → h≠648 ∧ h≠72)

instance (k h : ℤ) : Decidable (RayFilter k h) := by unfold RayFilter; infer_instance

def ray_ok (x y z e f g : ℤ) : Prop :=
  let k := x*y*z
  let h := offset x y z e f g
  RayFilter k h →
    ∀ r : Fin 32, r.val%2=1 → (4*(r.val:ℤ)*k+h)%128=32 →
      GateZ ((r.val:ℤ)*x+e) → GateZ ((r.val:ℤ)*y+f) → GateZ ((r.val:ℤ)*z+g) →
        Configurations x y z e f g

instance (x y z e f g : ℤ) : Decidable (Configurations x y z e f g) := by
  unfold Configurations AtSlot
  infer_instance

instance (x y z e f g : ℤ) : Decidable (ray_ok x y z e f g) := by
  unfold ray_ok
  infer_instance

set_option maxHeartbeats 16000000 in
theorem rays_table :
    ∀ x : Fin 7, 0 < x.val → ∀ y : Fin 19, x.val ≤ y.val →
    ∀ z : Fin 334, y.val ≤ z.val → x.val*y.val*z.val < 334 →
      ray_ok x.val y.val z.val (-1) (-1) (-1) ∧
      ray_ok x.val y.val z.val (-1) 1 1 ∧
      ray_ok x.val y.val z.val 1 (-1) 1 ∧
      ray_ok x.val y.val z.val 1 1 (-1) := by
  decide +kernel

theorem rays_mod3 {p K h u : ℤ} (hp : p%3≠0) (hu : u%3≠0)
    (he : 32*u^2=4*p*K+h) : K%3=0 ↔ h%3=2 := by
  have h32 := square3 hu
  rw [he,Int.add_emod,Int.mul_emod (4*p),Int.mul_emod 4] at h32
  rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;> rw [h] at h32 <;> norm_num at h32 <;> omega

theorem rays_filter {p K h u : ℤ} (hp : p%3≠0) (hu : u%3≠0)
    (h11 : 11 ≤ p) (h0 : 0 ≤ u) (hs : u%8=1 ∨ u%8=7)
    (hl : 4*u^2 < 79*p+801) (he : 32*u^2=4*p*K+h) : RayFilter K h := by
  refine ⟨rays_mod3 hp hu he,?_,?_,?_⟩
  · intro hk
    have hm : (32*u^2)%5≠4 := by
      rw [Int.mul_emod,sq,Int.mul_emod u]
      have t : u%5=0 ∨ u%5=1 ∨ u%5=2 ∨ u%5=3 ∨ u%5=4 := by omega
      rcases t with t|t|t|t|t <;> rw [t] <;> decide
    rwa [he,Int.add_emod,Int.mul_emod (4*p),hk,mul_zero,Int.zero_emod,zero_add,Int.emod_emod] at hm
  · intro hk
    nlinarith only [he,hl,mul_nonneg (sub_nonneg.mpr h11) (sub_nonneg.mpr hk)]
  · intro hk
    rw [hk] at he
    have hbound : h=648 ∨ h=72 → False := by
      intro ht
      have hp20 : p < 20 := by omega
      have hu19 : 19 ≤ u := by
        by_contra! h19
        have hlt : u^2 ≤ 18^2 := pow_le_pow_left₀ h0 (by omega) 2
        omega
      have hu25 : u < 25 := by
        by_contra! h25
        have hgt : 25^2 ≤ u^2 := pow_le_pow_left₀ (by decide) h25 2
        omega
      rw [show u=23 by omega] at he
      norm_num at he
      omega
    tauto

theorem rays_lift {x y z p : ℕ} {u e f g : ℤ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hprod : x*y*z < 334)
    (hp : p%2=1) (hu : u%2=1)
    (filter : RayFilter (x*y*z:ℤ) (offset x y z e f g))
    (he : SignedOne e) (hf : SignedOne f) (hg : SignedOne g) (hs : e*f*g = -1)
    (h1 : GateZ ((p:ℤ)*x+e)) (h2 : GateZ ((p:ℤ)*y+f)) (h3 : GateZ ((p:ℤ)*z+g))
    (hr : 32*u^2=4*(p:ℤ)*(x*y*z : ℤ)+offset x y z e f g) :
    Configurations x y z e f g := by
  have hx7 : x < 7 := by
    by_contra! h
    have : 7*7*7 ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
    omega
  have hy19 : y < 19 := by
    by_contra! h
    have : 1*19*19 ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul hx h) (by omega)
    omega
  have hz334 : z < 334 := by
    have : 1*1*z ≤ x*y*z := Nat.mul_le_mul_right z (Nat.mul_le_mul hx (by omega))
    omega
  have t := rays_table ⟨x,hx7⟩ hx ⟨y,hy19⟩ hxy ⟨z,hz334⟩ hyz hprod
  have h : ray_ok x y z e f g := by
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;>
      norm_num at hs <;> first | exact t.1 | exact t.2.1 | exact t.2.2.1 | exact t.2.2.2
  apply h filter ⟨p%32,by omega⟩
    (by change p%32%2=1; omega) _ (gate_mod h1) (gate_mod h2) (gate_mod h3)
  let k : ℤ := x*y*z
  have hm : 4*(p:ℤ)*k = 4*((p%32:ℕ):ℤ)*k+128*((p:ℤ)/32*k) := by
    rw [Int.natCast_mod]
    norm_num
    linear_combination 4*k * (Int.emod_add_mul_ediv (p:ℤ) 32).symm
  change 32*u^2 = 4*(p:ℤ)*k + _ at hr
  rw [hm] at hr
  change (4*((p%32:ℕ):ℤ)*k+offset x y z e f g)%128 = 32
  have := square32 hu
  omega

end TriangularPairs

/-! The first four affine laws for a split cofactor, including exact reduced triples.
The bound on the *region* of this theorem is part of the statement. -/
namespace TriangularPairs
open Arxiv.«2608.27697»

def Ray (p u a b c : ℕ) : Prop :=
  (4*u^2=17*p+33 ∧ a=p-1 ∧ b=2*p ∧ c=17*p) ∨
  (4*u^2=31*p+129 ∧ a=p ∧ b=2*p-1 ∧ c=31*p) ∨
  (4*u^2=41*p+201 ∧ a=p-1 ∧ b=2*p ∧ c=41*p) ∨
  (4*u^2=49*p+57 ∧ a=p ∧ b=7*p ∧ c=14*p-1)

def Four (p u : ℕ) : Prop :=
  4*u^2=17*p+33 ∨ 4*u^2=31*p+129 ∨ 4*u^2=41*p+201 ∨ 4*u^2=49*p+57

structure Strip (p u : ℕ) : Prop where
  prime : p.Prime
  lower : 5 ≤ p
  odd : Odd u
  support : ∀ q : ℕ, q.Prime → q ∣ u → Split q
  ceiling : 4*u^2 < 79*p+801

abbrev shift (p u : ℕ) : ℤ := 2*((p:ℤ)*u)^2

namespace Strip
variable {p u : ℕ}

theorem pos (S : Strip p u) : 0 < shift p u := by
  have hu : 0 < u := by have := Nat.odd_iff.mp S.odd; omega
  have hp := S.prime.pos
  unfold shift
  positivity

theorem odd_mul (S : Strip p u) : Odd (p*u) :=
  (S.prime.odd_of_ne_two (by have := S.lower; omega)).mul S.odd

theorem nonsquare (S : Strip p u) : ∀ s : ℤ, shift p u ≠ s^2 := by
  unfold shift
  rw [← Nat.cast_mul]
  exact twice_odd_nonsquare S.odd_mul

theorem no_three (S : Strip p u) : ¬3 ∣ u :=
  fun h => (show ¬Split 3 by unfold Split; decide) (S.support 3 (by decide) h)

theorem prime_floor (S : Strip p u) (h : HasTriangularPair (shift p u)) : 11 ≤ p := by
  by_contra! hp
  have hl := S.lower
  have hp2 := Nat.odd_iff.mp (S.prime.odd_of_ne_two (by omega))
  have hp9 : p≠9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) S.prime
  have hp7 : p=5 ∨ p=7 := by omega
  have hh := S.ceiling
  have hu19 : u < 19 := by
    by_contra! he
    have : 19^2 ≤ u^2 := Nat.pow_le_pow_left he 2
    omega
  have hg := split_of_primes u S.odd S.support
  have h3 := S.no_three
  unfold Split at hg
  have hu : u=1 ∨ u=7 ∨ u=17 := by omega
  rcases hp7 with rfl|rfl
  · obtain ⟨a,b,s,_,_,_,he⟩ := h
    have hn := nine_necessary (n:=shift 5 u) (a:=a) (b:=b) (s:=s) (by rw [he])
    rcases hu with rfl|rfl|rfl <;> exact (by decide : ¬ (_ ∧ _)) hn
  · have hm : Supported (7*u) 101 := by
      intro q hq _ hqu _
      rcases hq.dvd_mul.mp hqu with h7|h'
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h7]
        exact Or.inr rfl
      · exact S.support _ hq h'
    unfold shift at h
    rw [← Nat.cast_mul] at h
    have hb := obstruction_bound (by decide : Nat.Prime 101) S.odd_mul hm h
    rcases hu with rfl|rfl|rfl <;> norm_num at hb

theorem bound_product (S : Strip p u) (hp : 11 ≤ p) {x y z : ℕ} {e f g : ℤ}
    (hx : 0 < x) (he : SignedOne e) (hf : SignedOne f) (hg : SignedOne g)
    (hs : e*f*g = -1)
    (hr : 32*(u:ℤ)^2=4*(p:ℤ)*(x*y*z : ℤ)+offset x y z e f g) : x*y*z < 334 := by
  by_contra! h
  have h334 : (334:ℤ) ≤ x*y*z := by exact_mod_cast h
  have hp' : (11:ℤ) ≤ p := by omega
  have ht := offset_lower (x:=(x:ℤ)) (y:=(y:ℤ)) (z:=(z:ℤ))
    (by omega) (by positivity) (by positivity) he hf hg hs
  have hv := mul_le_mul_of_nonneg_left h334 (show 0 ≤ 4*(p:ℤ)-4 by omega)
  have hc : 4*(u:ℤ)^2 < 79*p+801 := by exact_mod_cast S.ceiling
  linarith only [ht,hv,hc,hr,hp']

theorem decode_slots (S : Strip p u) {a b c x y z : ℕ} {e f g : ℤ}
    (hx : Slot p a x e) (hy : Slot p b y f) (hz : Slot p c z g)
    (hr : 32*(u:ℤ)^2=4*(p:ℤ)*(x*y*z : ℤ)+offset x y z e f g)
    (hc : Configurations x y z e f g) : Ray p u a b c := by
  have h1 := hx.encode
  have h2 := hy.encode
  have h3 := hz.encode
  have h5 := S.lower
  have hsq : (u:ℤ)^2 = ↑(u^2) := by push_cast; rfl
  unfold Ray
  rcases hc with h|h|h|h|h
  all_goals
    obtain ⟨hX,hY,hZ,rfl,rfl,rfl⟩ := h
    rw [hX,hY,hZ,offset,hsq] at hr
    rw [hX] at h1
    rw [hY] at h2
    rw [hZ] at h3
    norm_num at hr h1 h2 h3
  · exfalso
    exact exclude_square_offset (u:=u) (j:=3) (d:=7) S.prime S.lower
      (split_of_primes u S.odd S.support) (by decide) (by decide) (by norm_num; linarith only [hr])
  all_goals omega

theorem reduced (S : Strip p u) {a b c : ℕ} (hw : Reduced (shift p u) a b c) :
    Ray p u a b c := by
  have hp := S.prime
  have hl := S.prime_floor hw.2.2.1.pair
  have hm : Supported (p*u) p := by
    intro q hq _ hd hne
    exact S.support q hq ((hq.dvd_mul.mp hd).resolve_left
      ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hne))
  unfold shift at hw
  rw [← Nat.cast_mul] at hw
  obtain ⟨hab,hbc,h1,h2,ht⟩ := hw
  obtain ⟨x,e,hx⟩ := slot hp hm S.odd_mul h1
  obtain ⟨y,f,hy⟩ := slot hp hm S.odd_mul h1.swap
  obtain ⟨z,g,hz⟩ := slot hp hm S.odd_mul h2.swap
  rw [hx.encode,hy.encode,hz.encode,Nat.cast_mul] at ht
  obtain ⟨hs,hr⟩ := expansion (p:=(p:ℤ)) (by omega) u hx.sign hy.sign hz.sign ht
  have hp2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp3 : ¬3 ∣ p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).not.mpr
    (by omega)
  have hu3 := S.no_three
  have hu2 := Nat.odd_iff.mp S.odd
  have hc : 4*(u:ℤ)^2 < 79*p+801 := by exact_mod_cast S.ceiling
  have hg := split_of_primes u S.odd S.support
  unfold Split at hg
  have hf := rays_filter (by omega : (p:ℤ)%3≠0) (by omega) (by omega) (by omega) (by omega) hc hr
  apply S.decode_slots hx hy hz hr
  exact rays_lift hx.pos (hx.mono hy hp.two_le hab) (hy.mono hz hp.two_le hbc)
    (S.bound_product hl hx.pos hx.sign hy.sign hz.sign hs hr) hp2 (by omega) hf
    hx.sign hy.sign hz.sign hs hx.next hy.next hz.next hr

end Strip
end TriangularPairs

/-! The ternary surface is not merely necessary. On odd coordinates its parity
automatically supplies an integral square root. This gives the converse on every ray. -/
namespace TriangularPairs
open Arxiv.«2608.27697»

theorem multiple_eight {r : ℤ} (hd : 64 ∣ r^2) : 8 ∣ r := by
  have ht : ∀ i : Fin 64, (i.val:ℤ)^2%64=0 → (i.val:ℤ)%8=0 := by decide +kernel
  have h := ht ⟨(r%64).toNat,by omega⟩
  change (((r%64).toNat:ℕ):ℤ)^2%64=0 → (((r%64).toNat:ℕ):ℤ)%8=0 at h
  have hp : r^2 ≡ (((r%64).toNat:ℕ):ℤ)^2 [ZMOD 64] := by
    apply Int.ModEq.pow
    unfold Int.ModEq
    omega
  unfold Int.ModEq at hp
  rw [Int.dvd_iff_emod_eq_zero] at hd ⊢
  omega

theorem surface_core {n : ℤ} {a b c : ℕ} (hn : 0 < n) (hns : ∀ r : ℤ, n ≠ r^2)
    (ha : 0 < a) (hb : 0 < b)
    (H : xyz (2*(a:ℤ)+1) (2*(b:ℤ)+1) (2*(c:ℤ)+1) = 1+64*n) : Core n a b c := by
  let x := 2*(a:ℤ)+1
  let y := 2*(b:ℤ)+1
  let z := 2*(c:ℤ)+1
  have hs : (x*y+z)^2 = 64*(T a*T b+n) := by
    change xyz x y z = 1+64*n at H
    have h1 : 8*T a+1=x^2 := eightT a
    have h2 : 8*T b+1=y^2 := eightT b
    unfold xyz at H
    linear_combination H - (y^2-1)*h1 - 8*T a*h2
  obtain ⟨r,hr⟩ := multiple_eight (show (64:ℤ) ∣ (x*y+z)^2 from ⟨_,hs⟩)
  have hp : 0 < x*y+z := by unfold x y z; positivity
  have hw : Witness n a b := by
    refine ⟨ha,hb,r,by omega,?_⟩
    rw [hr] at hs
    linarith only [hs]
  exact close hn hns hw (core_mirror hw H)

theorem Ray.core {p u a b c : ℕ} (hr : Ray p u a b c) (S : Strip p u) :
    a < b ∧ b < c ∧ Core (shift p u) a b c := by
  have hp := S.lower
  have hpos := S.pos
  have hns := S.nonsquare
  rcases hr with h|h|h|h
  all_goals
    obtain ⟨he,ha,hb,hc⟩ := h
    rw [ha,hb,hc]
    refine ⟨by omega,by omega,surface_core hpos hns (by omega) (by omega) ?_⟩
    unfold shift xyz
    have ht := congrArg (fun x : ℕ => (x:ℤ)) he
    rw [Nat.cast_sub (by omega)]
    norm_num at ht ⊢
    linear_combination -32*(p:ℤ)^2*ht

theorem Ray.four {p u a b c : ℕ} (hr : Ray p u a b c) : Four p u := by
  unfold Ray at hr
  unfold Four
  tauto

theorem Four.realize {p u : ℕ} (h : Four p u) : ∃ a b c, Ray p u a b c := by
  rcases h with h|h|h|h
  · exact ⟨p-1,2*p,17*p,Or.inl ⟨h,rfl,rfl,rfl⟩⟩
  · exact ⟨p,2*p-1,31*p,Or.inr (Or.inl ⟨h,rfl,rfl,rfl⟩)⟩
  · exact ⟨p-1,2*p,41*p,Or.inr (Or.inr (Or.inl ⟨h,rfl,rfl,rfl⟩))⟩
  · exact ⟨p,7*p,14*p-1,Or.inr (Or.inr (Or.inr ⟨h,rfl,rfl,rfl⟩))⟩

namespace Strip
variable {p u : ℕ}

theorem reduced_iff (S : Strip p u) (a b c : ℕ) :
    Reduced (shift p u) a b c ↔ Ray p u a b c := by
  refine ⟨S.reduced,fun h => ?_⟩
  obtain ⟨hab,hbc,hc⟩ := h.core S
  exact ⟨hab.le,hbc.le,hc.ab,hc.ac,hc.sum⟩

/-- The four and only four attainable laws in the strip. -/
theorem four_iff (S : Strip p u) : HasTriangularPair (shift p u) ↔ Four p u := by
  constructor
  · intro h
    obtain ⟨_,_,_,r⟩ := reduced_triple S.pos S.nonsquare h
    exact (S.reduced r).four
  · intro h
    obtain ⟨_,_,_,r⟩ := h.realize
    exact (r.core S).2.2.ab.pair

theorem unique (S : Strip p u) {a b c i j k : ℕ}
    (h : Reduced (shift p u) a b c) (h' : Reduced (shift p u) i j k) :
    a=i ∧ b=j ∧ c=k := by
  have h11 := S.prime_floor h.2.2.1.pair
  have hodd := Nat.odd_iff.mp (S.prime.odd_of_ne_two (by omega))
  have r := S.reduced h
  have r' := S.reduced h'
  unfold Ray at r r'
  omega

theorem height (S : Strip p u) {a b c : ℕ} (h : Ray p u a b c) :
    IsLeast {B : ℕ | ∃ i j, Witness (shift p u) i j ∧ max i j = B} b := by
  have r := (S.reduced_iff a b c).mpr h
  refine ⟨⟨_,_,r.2.2.1,max_eq_right r.1⟩,?_⟩
  rintro _ ⟨i,j,hij,rfl⟩
  obtain ⟨_,_,_,hr,hb⟩ := bounded_triple S.pos S.nonsquare hij
  rw [(S.unique r hr).2.1]
  exact hb

theorem triad (S : Strip p u) {A B C : ℕ} (r : Ray p u A B C) :
    Triad (shift p u) A B C := by
  obtain ⟨hab,hbc,h⟩ := r.core S
  refine ⟨S.pos,S.nonsquare,⟨hab,hbc⟩,h,?_⟩
  intro i j k hw
  exact S.unique hw ((S.reduced_iff A B C).mpr r)

/-- Every solution, not just the least-height solution, on each of the four laws. -/
theorem address (S : Strip p u) {A B C : ℕ} (r : Ray p u A B C) (a b : ℕ) :
    (a ≤ b ∧ Witness (shift p u) a b) ↔ ∃! iw : Fin 3 × List Bool,
      walk3 (shift p u) A B C iw.1 iw.2 = (a,b) :=
  (S.triad r).address a b

theorem first_five (S : Strip p u) {A B C : ℕ} (r : Ray p u A B C) (a b : ℕ) :
    (a ≤ b ∧ Witness (shift p u) a b ∧ b ≤ nextHeight A B C) ↔
    (a=A ∧ b=B) ∨ (a=A ∧ b=C) ∨ (a=B ∧ b=C) ∨
      (a=A ∧ b=nextHeight A B C) ∨ (a=B ∧ b=nextHeight A B C) :=
  (S.triad r).first_five a b

end Strip

theorem four_ray_classification {p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : Odd u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ u → Split q) (h : 4*u^2 < 79*p+801) :
    HasTriangularPair (2*((p:ℤ)*u)^2) ↔
      4*u^2=17*p+33 ∨ 4*u^2=31*p+129 ∨ 4*u^2=41*p+201 ∨ 4*u^2=49*p+57 :=
  (show Strip p u from ⟨hp,hp5,hu,hs,h⟩).four_iff

end TriangularPairs

/-! Each ray is needed; the open upper boundary is an actual transition.
No computation in this module assumes that the candidate classification is true. -/
namespace TriangularPairs
open Arxiv.«2608.27697»

theorem short_prime {p : ℕ} (h : 2 ≤ p ∧ ∀ j : Fin (p.sqrt+1), 2 ≤ j.val → ¬ j.val ∣ p) :
    Nat.Prime p :=
  Nat.prime_def_le_sqrt.mpr ⟨h.1,fun m hm hl => h.2 ⟨m,by omega⟩ hm⟩

theorem prime_allowed {q : ℕ} (hq : q.Prime) (hs : Split q) :
    ∀ r, Nat.Prime r → r ∣ q → Split r := by
  intro r hr hd
  rwa [(Nat.prime_dvd_prime_iff_eq hr hq).mp hd]

theorem all_four_occur :
    (Strip 563 49 ∧ Reduced (shift 563 49) 562 1126 9571) ∧
    (Strip 12637 313 ∧ Reduced (shift 12637 313) 12637 25273 391747) ∧
    (Strip 15683 401 ∧ Reduced (shift 15683 401) 15682 31366 643003) ∧
    (Strip 1531 137 ∧ Reduced (shift 1531 137) 1531 10717 21433) := by
  have h1 : Strip 563 49 := ⟨attained.prime,attained.lower,attained.odd,attained.support,by decide⟩
  have h2 : Strip 12637 313 := ⟨short_prime (by decide +kernel),by decide,by decide,
    prime_allowed (short_prime (by decide +kernel)) (by unfold Split;decide),by decide⟩
  have h3 : Strip 15683 401 := ⟨short_prime (by decide +kernel),by decide,by decide,
    prime_allowed (short_prime (by decide +kernel)) (by unfold Split;decide),by decide⟩
  have h4 : Strip 1531 137 := ⟨short_prime (by decide +kernel),by decide,by decide,
    prime_allowed (short_prime (by decide +kernel)) (by unfold Split;decide),by decide⟩
  refine ⟨⟨h1,(h1.reduced_iff ..).mpr ?_⟩,⟨h2,(h2.reduced_iff ..).mpr ?_⟩,
    ⟨h3,(h3.reduced_iff ..).mpr ?_⟩,⟨h4,(h4.reduced_iff ..).mpr ?_⟩⟩ <;> unfold Ray <;> decide

theorem fifth_point :
    Nat.Prime 76717 ∧ Odd (1231:ℕ) ∧ (∀ q : ℕ, Nat.Prime q → q ∣ 1231 → Split q) ∧
    4*1231^2=79*76717+801 ∧ ¬Four 76717 1231 ∧
    (17837308539290258:ℤ)=shift 76717 1231 ∧
    Witness (shift 76717 1231) 76717 153433 := by
  refine ⟨short_prime (by decide +kernel),by decide,prime_allowed (short_prime (by decide +kernel)) (by unfold Split; decide),
    by decide,by unfold Four;decide,by decide,by decide,by decide,5887032429,by decide,by decide⟩

theorem strict_cut_required :
    ¬(∀ p u : ℕ, p.Prime → 5 ≤ p → Odd u → (∀ q : ℕ, Nat.Prime q → q ∣ u → Split q) →
        4*u^2 ≤ 79*p+801 → HasTriangularPair (shift p u) → Four p u) := by
  obtain ⟨hp,hu,hs,he,h4,_,hw⟩ := fifth_point
  exact fun h => h4 (h 76717 1231 hp (by decide) hu hs he.le hw.pair)

end TriangularPairs

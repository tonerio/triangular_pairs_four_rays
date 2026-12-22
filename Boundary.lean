module

public import Solution

@[expose] public section

namespace TriangularPairs.Boundary
open TriangularPairs
private theorem gap (a z x : ℤ) (ha : 0 ≤ a) (h : z^2 = x)
    (hl : a^2 < x) (hu : x < (a+1)^2) : False := by
  have eq : |z|^2 = x := by rw [sq_abs,h]
  rcases le_or_gt |z| a with hz|hz
  · have b := pow_le_pow_left₀ (abs_nonneg z) hz 2
    linarith
  · have b := pow_le_pow_left₀ (show 0 ≤ a+1 by omega) (show a+1 ≤ |z| by omega) 2
    linarith

private theorem slot {p a : ℕ} (ha : 0 < a) (hle : a < 2*p) (hh : p ∣ a ∨ p ∣ a+1) :
    ∃ X : ℤ, 2*T a = p*X ∧
      (X=(p:ℤ)-1 ∨ X=p+1 ∨ X=4*p-2) := by
  rw [twoT]
  rcases hh with h|h
  · have ht := Nat.eq_of_dvd_of_lt_two_mul ha.ne' h hle
    subst a
    exact ⟨_,rfl,Or.inr (Or.inl rfl)⟩
  · by_cases e : a+1=2*p
    · have eq : (a:ℤ) = 2*p-1 := by omega
      exact ⟨_,by rw [eq]; ring,Or.inr (Or.inr (rfl : (4*(p:ℤ)-2) = _))⟩
    · have ht := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      have eq : (a:ℤ) = p-1 := by omega
      exact ⟨_,by rw [eq]; ring,Or.inl (rfl : (p:ℤ)-1 = _)⟩

private theorem six {p x y z : ℤ} (hp : 113 ≤ p) (hz : z^2=x*y+34*p+66)
    (hx : x=p-1 ∨ x=p+1 ∨ x=4*p-2) (hy : y=p-1 ∨ y=p+1 ∨ y=4*p-2) : False := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact gap (p+15) _ _ (by omega) hz (by nlinarith) (by nlinarith)
  · exact gap (p+16) _ _ (by omega) hz (by nlinarith) (by nlinarith)
  · exact gap (2*p+7) _ _ (by omega) hz (by nlinarith) (by nlinarith)
  · exact gap (p+16) _ _ (by omega) hz (by nlinarith) (by nlinarith)
  · exact gap (p+17) _ _ (by omega) hz (by nlinarith) (by nlinarith)
  · exact gap (2*p+8) _ _ (by omega) hz (by nlinarith) (by nlinarith)
  · exact gap (2*p+7) _ _ (by omega) hz (by nlinarith) (by nlinarith)
  · exact gap (2*p+8) _ _ (by omega) hz (by nlinarith) (by nlinarith)
  · exact gap (4*p+2) _ _ (by omega) hz (by nlinarith) (by nlinarith)

theorem first_height {p u : ℕ} (hp : Nat.Prime p) (hl : 113 ≤ p)
    (hm : Supported (p*u) p) (ho : Odd (p*u)) (edge : 4*u^2 = 17*p+33) :
    Witness (2*((p*u:ℕ):ℤ)^2) (p-1) (2*p) ∧
    ∀ a b, Witness (2*((p*u:ℕ):ℤ)^2) a b → 2*p ≤ max a b := by
  have he : 4*(u:ℤ)^2=17*p+33 := by exact_mod_cast edge
  constructor
  · refine ⟨by omega,by omega,(p:ℤ)*(p+4),by have := hp.pos; positivity,?_⟩
    have hx := twoT (p-1)
    rw [Nat.cast_sub (by omega : 1 ≤ p)] at hx
    have hy := twoT (2*p)
    push_cast at hx hy ⊢
    have hr : T (2*p)= (p:ℤ)*(2*p+1) := by linarith
    rw [hr]
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination (p:ℤ)*(2*p+1) * hx + (p:ℤ)^2 * he
  · rintro a b ⟨ha,hb,s,_,hs⟩
    by_contra! hlt
    obtain ⟨x,hx,cx⟩ := slot ha (by omega) (hit hm ho hp hs)
    have rev : T b*T a + 2*((p*u:ℕ):ℤ)^2 = s^2 := by rw [mul_comm (T b),hs]
    obtain ⟨y,hy,cy⟩ := slot hb (by omega) (hit hm ho hp rev)
    have eq : (2*s)^2 = (p:ℤ)^2*(x*y+34*p+66) := by
      have heq := congrArg₂ (· * ·) hx hy
      push_cast at hs
      linear_combination -4*hs + heq + 2*(p:ℤ)^2*he
    have div : (p:ℤ) ∣ (2*s)^2 := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    obtain ⟨z,hz⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow div
    rw [hz,mul_pow] at eq
    exact six (by omega) (mul_left_cancel₀ (by have := hp.pos; positivity) eq) cx cy
/-- The side condition p ≥ 113 is automatic under the split
cofactor hypothesis. In fact the very first parameter pair is (49,563). -/
theorem all_edges {p u : ℕ} (hp : p.Prime) (hu : Odd u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ u → Split q)
    (edge : 4*u^2 = 17*p+33) :
    49 ≤ u ∧ 563 ≤ p ∧ Witness (2*((p*u:ℕ):ℤ)^2) (p-1) (2*p) ∧
    ∀ a b, Witness (2*((p*u:ℕ):ℤ)^2) a b → 2*p ≤ max a b := by
  have he : u^2%17 = 4 := by omega
  have h3 : ¬ 3 ∣ u := fun h => (show ¬Split 3 by unfold Split; decide) (hs 3 (by decide) h)
  have h8 := split_of_primes u hu hs
  have hu49 : 49 ≤ u := by
    by_contra! small
    have check : ∀ t : Fin 49, t.val^2%17=4 → t.val%2=1 →
        (t.val%8=1 ∨ t.val%8=7) → 3 ∣ t.val := by decide +kernel
    exact h3 (check ⟨u,small⟩ he (Nat.odd_iff.mp hu) h8)
  have hp563 : 563 ≤ p := by nlinarith
  have hm : Supported (p*u) p := by
    intro q hq _ hd hne
    exact hs q hq ((hq.dvd_mul.mp hd).resolve_left ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hne))
  exact ⟨hu49,hp563,first_height hp (by omega) hm ((hp.odd_of_ne_two (by omega)).mul hu) edge⟩

theorem concrete :
    Witness 1522085138 562 1126 ∧
    ∀ a b, Witness 1522085138 a b → 1126 ≤ max a b := by
  have hp : Nat.Prime 563 := by decide +kernel
  have hd : Supported (563*49) 563 := by
    intro q hq _ h he
    have ht : q ∣ 49 :=
      (hq.dvd_mul.mp h).resolve_left ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr he)
    have hq' : q ∣ 7 := hq.dvd_of_dvd_pow (n:=2) ht
    have eq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hq'
    rw [eq]
    right; decide
  exact first_height (p:=563) (u:=49) hp (by decide) hd (by decide) (by decide)
end TriangularPairs.Boundary

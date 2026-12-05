import OMAStatements.S_mo_441966
import Mathlib

open scoped Pointwise
open Subgroup MonoidHom

theorem OMA.solution : type_of% @OMA.S_mo_441966.main := by
  intro G _ _ _ p q _ _ hp hq P Q R hR hPQR hCP _
  classical
  obtain ⟨y, hy, hyu⟩ := (Nat.card_eq_two_iff' (1 : R)).mp hR
  set t : G := y.1
  have ht : t ∈ (R : Subgroup G) := y.2
  have ht1 : t ≠ 1 := fun h => hy (Subtype.ext h)
  have hRt : ∀ s ∈ (R : Subgroup G), s = 1 ∨ s = t := fun s hs =>
    if h1 : s = 1 then Or.inl h1 else Or.inr (congrArg Subtype.val (hyu ⟨s, hs⟩ fun h => h1 (congrArg Subtype.val h)))
  have ht2 : t * t = 1 := by
    have h := pow_card_eq_one' (G := R) (x := ⟨t, ht⟩); rw [hR, pow_two] at h; exact congrArg Subtype.val h
  have hPc : ∀ x ∈ (P : Subgroup G), t * x = x * t := fun x hx =>
    (Subgroup.mem_centralizer_iff.mp ((hCP ▸ hx).2)) t ht
  have hN : normalizer (R : Subgroup G) ≤ centralizer ((R : Subgroup G) : Set G) := fun g hg => by
    rw [Subgroup.mem_centralizer_iff]; intro s hs
    have hgt : g * t * g⁻¹ = t := (hRt _ ((mem_normalizer_iff.mp hg t).mp ht)).resolve_left (by simpa using ht1)
    rcases hRt s hs with rfl | rfl
    · simp
    · calc t * g = g * t * g⁻¹ * g := by rw [hgt]
        _ = g * t := by group
  set φ := transferSylow R hN; set K := φ.ker
  have htK : t ∉ K := fun h => ht1 ((Subgroup.disjoint_def.mp (ker_transferSylow_disjoint R hN (R : Subgroup G) R.isPGroup')) h ht)
  have hodd : ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → ∀ H : Sylow r G, (H : Subgroup G) ≤ K := fun r _ hr H h hh => by
    obtain ⟨n, hn⟩ := H.isPGroup'.exists_card_eq
    have hc : Nat.Coprime (Nat.card H) 2 := hn ▸ ((Nat.coprime_primes Fact.out Nat.prime_two).mpr hr).pow_left n
    have h1 : φ h ^ Nat.card H = 1 := by
      rw [← map_pow, show h ^ Nat.card H = 1 from congrArg Subtype.val (pow_card_eq_one' (G := H) (x := ⟨h, hh⟩)), map_one]
    have h2 : φ h ^ 2 = 1 := by have := pow_card_eq_one' (G := R) (x := φ h); rwa [hR] at this
    have := pow_gcd_eq_one.mpr ⟨h1, h2⟩; rwa [hc, pow_one] at this
  have hPK := hodd p hp P; have hQK := hodd q hq Q
  have hKPQ : ∀ k ∈ K, ∃ x ∈ (P : Subgroup G), ∃ y ∈ (Q : Subgroup G), k = x * y := fun k hk => by
    obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, s, hs, rfl⟩ : k ∈ (P : Set G) * (Q : Set G) * (R : Set G) := hPQR.symm ▸ trivial
    refine ⟨x, hx, y, hy, ?_⟩
    rcases hRt s hs with rfl | rfl
    · simp
    · exfalso; apply htK
      have := K.mul_mem (K.inv_mem (K.mul_mem (hPK hx) (hQK hy))) hk
      rwa [show (x * y)⁻¹ * (x * y * t) = t by group] at this
  have htmem : t ∈ ((K ⊔ normalizer (Q : Subgroup G) : Subgroup G) : Set G) := by
    rw [sup_comm, show normalizer ((Q : Subgroup G) : Set G) ⊔ K = ⊤ from Sylow.normalizer_sup_eq_top' (N := K) Q hQK]; trivial
  rw [normal_mul K (normalizer (Q : Subgroup G))] at htmem
  obtain ⟨k, hk, g, hg, hkg⟩ := htmem
  obtain ⟨x, hx, y, hy, rfl⟩ := hKPQ k hk
  have ha : x⁻¹ * t ∈ normalizer (Q : Subgroup G) := by
    have := mul_mem (le_normalizer hy) hg; rwa [show y * g = x⁻¹ * t by rw [← hkg]; group] at this
  have htQ : t ∈ normalizer (Q : Subgroup G) := by
    obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
    have hpow := pow_mem ha (Nat.card P)
    rw [Commute.mul_pow (hPc x⁻¹ (P.inv_mem hx)).symm,
        show x⁻¹ ^ Nat.card P = 1 from congrArg Subtype.val (pow_card_eq_one' (G := P) (x := ⟨x⁻¹, P.inv_mem hx⟩)),
        one_mul] at hpow
    obtain ⟨m, hm⟩ : Odd (Nat.card P) := hn ▸ ((Fact.out : p.Prime).odd_of_ne_two hp).pow
    rwa [hm, pow_succ, pow_mul, pow_two, ht2, one_pow, one_mul] at hpow
  have hRN : (R : Subgroup G) ≤ normalizer (Q : Subgroup G) := fun s hs => by
    rcases hRt s hs with rfl | rfl
    · exact one_mem _
    · exact htQ
  have hH : (((Q : Subgroup G) ⊔ (R : Subgroup G) : Subgroup G) : Set G) = (Q : Set G) * (R : Set G) :=
    coe_mul_of_right_le_normalizer_left (Q : Subgroup G) (R : Subgroup G) hRN
  rw [← hH]
  intro z hz
  have hle : normalClosure ((R : Subgroup G) : Set G) ≤ (Q : Subgroup G) ⊔ (R : Subgroup G) := by
    rw [normalClosure, closure_le]; intro w hw
    obtain ⟨a, ha', hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hw
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    rcases hRt a ha' with rfl | rfl
    · simp
    · obtain ⟨_, ⟨x', hx', y', hy', rfl⟩, s', hs', hc⟩ : c⁻¹ ∈ (P : Set G) * (Q : Set G) * (R : Set G) := hPQR.symm ▸ trivial
      have hc' : c = s'⁻¹ * y'⁻¹ * x'⁻¹ := by rw [← inv_inv c, ← hc]; group
      have hxt : x'⁻¹ * t * x' = t := by
        calc x'⁻¹ * t * x' = x'⁻¹ * (x' * t) := by rw [mul_assoc, hPc x' hx']
          _ = t := by group
      have e : c * t * c⁻¹ = s'⁻¹ * y'⁻¹ * t * y' * s' := by
        rw [hc']; calc s'⁻¹ * y'⁻¹ * x'⁻¹ * t * (s'⁻¹ * y'⁻¹ * x'⁻¹)⁻¹ = s'⁻¹ * y'⁻¹ * (x'⁻¹ * t * x') * y' * s' := by group
          _ = s'⁻¹ * y'⁻¹ * t * y' * s' := by rw [hxt]
      rw [SetLike.mem_coe, e]
      exact mul_mem (mul_mem (mul_mem (mul_mem (inv_mem (mem_sup_right hs')) (inv_mem (mem_sup_left hy'))) (mem_sup_right ha')) (mem_sup_left hy')) (mem_sup_right hs')
  exact hle hz

import OMAStatements.S_mo_70501
import Mathlib

namespace OMA.P_mo_70501

open Finset OMA.S_mo_70501

/-- A tile map on `range N`: each `x` lies in its tile, tiles stay in `range N`, are historic,
and every element of a tile has the same tile. -/
def LT (u v N : ℕ) (T : ℕ → Finset ℕ) : Prop :=
  ∀ x < N, x ∈ T x ∧ T x ⊆ range N ∧ IsHistoric u v (T x) ∧ ∀ y ∈ T x, T y = T x

lemma final {u v N : ℕ} {T : ℕ → Finset ℕ} (hN : 1 < N) (h : LT u v N T) :
    ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (Finset ℕ),
      (∀ A ∈ P, IsHistoric u v A) ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      P.biUnion id = range (n + 1) := by
  refine ⟨N - 1, by omega, (range N).image T, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    exact (h x (mem_range.mp hx)).2.2.1
  · intro A hA B hB hAB
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    show Disjoint (T x) (T y)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    apply hAB
    have h1 := (h x (mem_range.mp hx)).2.2.2 z hzx
    have h2 := (h y (mem_range.mp hy)).2.2.2 z hzy
    rw [← h1, h2]
  · have : N - 1 + 1 = N := by omega
    rw [this]
    ext z
    simp only [mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨A, ⟨x, hx, rfl⟩, hz⟩
      exact (h x (mem_range.mp hx)).2.1 hz
    · intro hz
      exact ⟨T z, ⟨z, hz, rfl⟩, (h z (mem_range.mp hz)).1⟩

lemma LT_swap {u v N : ℕ} {T : ℕ → Finset ℕ} (h : LT u v N T) : LT v u N T := by
  intro x hx
  obtain ⟨h1, h2, ⟨a, b, c, h3, h4, h5, h6⟩, h7⟩ := h x hx
  exact ⟨h1, h2, ⟨a, b, c, h3, h4, h5, by rw [h6, Finset.pair_comm]⟩, h7⟩

lemma scale {u v N g : ℕ} {T : ℕ → Finset ℕ} (hg : 0 < g) (h : LT u v N T) :
    LT (g * u) (g * v) (g * N) (fun x => (T (x / g)).image (fun y => g * y + x % g)) := by
  intro x hx
  have hxg : x / g < N := by
    rw [Nat.div_lt_iff_lt_mul hg]; linarith [mul_comm g N]
  obtain ⟨h1, h2, h3, h4⟩ := h (x / g) hxg
  have hr : x % g < g := Nat.mod_lt _ hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨x / g, h1, Nat.div_add_mod x g⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have := mem_range.mp (h2 hz)
    rw [mem_range]
    nlinarith
  · obtain ⟨a, b, c, hab, hbc, hT, hd⟩ := h3
    refine ⟨g * a + x % g, g * b + x % g, g * c + x % g, by nlinarith, by nlinarith, ?_, ?_⟩
    · show Finset.image (fun y => g * y + x % g) (T (x / g)) = _
      rw [hT]; simp [Finset.image_insert, Finset.image_singleton]
    · have e1 : g * c + x % g - (g * b + x % g) = g * (c - b) := by
        rw [Nat.add_sub_add_right, Nat.mul_sub_left_distrib]
      have e2 : g * b + x % g - (g * a + x % g) = g * (b - a) := by
        rw [Nat.add_sub_add_right, Nat.mul_sub_left_distrib]
      rw [e1, e2]
      have := congrArg (Finset.image (g * ·)) hd
      simpa [Finset.image_insert, Finset.image_singleton] using this
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hdiv : (g * z + x % g) / g = z := by
      rw [Nat.mul_add_div hg, Nat.div_eq_of_lt hr, add_zero]
    have hmod : (g * z + x % g) % g = x % g := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
    simp only [hdiv, hmod, h4 z hz]

lemma transfer {u v N : ℕ} (S : Finset (ℕ × ℕ)) (Tg : ℕ × ℕ → Finset (ℕ × ℕ)) (φ : ℕ × ℕ → ℕ)
    (hinj : Set.InjOn φ S) (himg : S.image φ = range N) (h1 : ∀ p ∈ S, p ∈ Tg p)
    (h2 : ∀ p ∈ S, Tg p ⊆ S) (h3 : ∀ p ∈ S, ∀ p' ∈ Tg p, Tg p' = Tg p)
    (hh : ∀ p ∈ S, IsHistoric u v ((Tg p).image φ)) : ∃ T, LT u v N T := by
  refine ⟨fun x => (Tg (Function.invFunOn φ S x)).image φ, ?_⟩
  intro x hx
  have hxS : ∃ p ∈ (S : Set (ℕ × ℕ)), φ p = x := by
    have : x ∈ S.image φ := by rw [himg]; exact mem_range.mpr hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp this
    exact ⟨p, hp, rfl⟩
  have hpS : Function.invFunOn φ S x ∈ S := Function.invFunOn_mem hxS
  have hpx : φ (Function.invFunOn φ S x) = x := Function.invFunOn_eq hxS
  refine ⟨?_, ?_, hh _ hpS, ?_⟩
  · exact mem_image.mpr ⟨_, h1 _ hpS, hpx⟩
  · intro y hy
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hy
    rw [← himg]; exact mem_image.mpr ⟨p', h2 _ hpS hp', rfl⟩
  · intro y hy
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hy
    have hp'S : p' ∈ S := h2 _ hpS hp'
    have hinv : Function.invFunOn φ S (φ p') = p' := by
      have e : ∃ a ∈ (S : Set (ℕ × ℕ)), φ a = φ p' := ⟨p', hp'S, rfl⟩
      exact hinj (Function.invFunOn_mem e) hp'S (Function.invFunOn_eq e)
    show (Tg (Function.invFunOn φ S (φ p'))).image φ = _
    rw [hinv, h3 _ hpS p' hp']

/-! The grid: rows `0..5`, columns `k < s`; cell `(q, k)` is the number `q * s + (k * u) % s`. -/

def triT (t : ℕ) (j : Bool) : Finset (ℕ × ℕ) :=
  if j then {(t, 0), (t, 1), (t + 1, 0)} else {(t, 2), (t + 1, 1), (t + 1, 2)}

def pairT (b t : ℕ) : Bool → Bool → Finset (ℕ × ℕ)
  | true, true => {(t, b), (t, b + 1), (t + 1, b)}
  | true, false => {(t + 1, b + 1), (t + 2, b), (t + 2, b + 1)}
  | false, true => {(t, b), (t, b + 1), (t + 1, b + 1)}
  | false, false => {(t + 1, b), (t + 2, b), (t + 2, b + 1)}

def triOf (t q k : ℕ) : Finset (ℕ × ℕ) :=
  triT t (decide (((q - t) = 0 ∧ k < 2) ∨ ((q - t) = 1 ∧ k = 0)))

def pairOf (b t : ℕ) (β : Bool) (q k : ℕ) : Finset (ℕ × ℕ) :=
  pairT b t β (decide ((q - t) = 0 ∨ ((q - t) = 1 ∧ (k = b ↔ β = true))))

def bS (o k : ℕ) : ℕ := k - (k + o) % 2

def Tg (u v : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if (u + v) % 2 = 1 ∧ p.2 < 3 then triOf (p.1 - p.1 % 2) p.1 p.2
  else pairOf (bS ((u + v) % 2) p.2) (p.1 - p.1 % 3)
    (decide (bS ((u + v) % 2) p.2 * u % (u + v) < v)) p.1 p.2

def φ (u s : ℕ) (p : ℕ × ℕ) : ℕ := p.1 * s + p.2 * u % s

lemma pairT_key (b t : ℕ) (β j : Bool) (p : ℕ × ℕ) (h : p ∈ pairT b t β j) :
    (b ≤ p.2 ∧ p.2 ≤ b + 1 ∧ t ≤ p.1 ∧ p.1 ≤ t + 2) ∧ pairOf b t β p.1 p.2 = pairT b t β j := by
  cases β <;> cases j <;> simp only [pairT, mem_insert, mem_singleton] at h <;>
    rcases h with rfl | rfl | rfl <;> simp [pairOf, pairT]

lemma triT_key (t : ℕ) (j : Bool) (p : ℕ × ℕ) (h : p ∈ triT t j) :
    (p.2 < 3 ∧ t ≤ p.1 ∧ p.1 ≤ t + 1) ∧ triOf t p.1 p.2 = triT t j := by
  cases j <;> simp only [triT, mem_insert, mem_singleton, Bool.false_eq_true, if_true,
    if_false] at h <;> rcases h with rfl | rfl | rfl <;> simp [triOf, triT]

lemma pair_self (b t q k : ℕ) (β : Bool) (hq : t ≤ q ∧ q ≤ t + 2) (hk : b ≤ k ∧ k ≤ b + 1) :
    (q, k) ∈ pairOf b t β q k := by
  obtain rfl | rfl | rfl : q = t ∨ q = t + 1 ∨ q = t + 2 := by omega
  all_goals obtain rfl | rfl : k = b ∨ k = b + 1 := by omega
  all_goals cases β <;> simp [pairOf, pairT]

lemma tri_self (t q k : ℕ) (hq : t ≤ q ∧ q ≤ t + 1) (hk : k < 3) : (q, k) ∈ triOf t q k := by
  obtain rfl | rfl : q = t ∨ q = t + 1 := by omega
  all_goals obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals simp [triOf, triT]

lemma gaps (u v a b : ℕ) (h : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    ({a, b} : Finset ℕ) = {u, v} := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.pair_comm _ _

lemma cnext (u v b : ℕ) (hu : 0 < u) (hv : 0 < v) :
    (b * u % (u + v) < v → (b + 1) * u % (u + v) = b * u % (u + v) + u) ∧
    (v ≤ b * u % (u + v) → (b + 1) * u % (u + v) = b * u % (u + v) - v) := by
  have hlt : b * u % (u + v) < u + v := Nat.mod_lt _ (by omega)
  have e : (b + 1) * u % (u + v) = (b * u % (u + v) + u) % (u + v) := by
    rw [add_mul, one_mul, Nat.add_mod, Nat.mod_eq_of_lt (show u < u + v by omega)]
  constructor
  · intro h
    rw [e, Nat.mod_eq_of_lt (by omega)]
  · intro h
    rw [e, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma core (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (hcop : Nat.Coprime u v) :
    ∃ T, LT u v (6 * (u + v)) T := by
  have hv : 0 < v := by omega
  set s := u + v with hs
  have hspos : 0 < s := by omega
  have hgcd : Nat.gcd s u = 1 := by
    rw [hs, Nat.gcd_self_add_left]; exact Nat.Coprime.symm hcop
  set S : Finset (ℕ × ℕ) := range 6 ×ˢ range s with hS
  have hinj : Set.InjOn (φ u s) S := by
    rintro ⟨q, k⟩ hp ⟨q', k'⟩ hp' he
    simp only [hS, coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
    simp only [φ] at he
    have hr : k * u % s < s := Nat.mod_lt _ hspos
    have hr' : k' * u % s < s := Nat.mod_lt _ hspos
    have e1 : ∀ a r, r < s → (a * s + r) % s = r ∧ (a * s + r) / s = a := fun a r hr => by
      constructor
      · rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
      · rw [Nat.mul_comm, Nat.mul_add_div hspos, Nat.div_eq_of_lt hr, add_zero]
    have em : k * u % s = k' * u % s := by
      rw [← (e1 q _ hr).1, he, (e1 q' _ hr').1]
    have eq : q = q' := by
      rw [← (e1 q _ hr).2, he, (e1 q' _ hr').2]
    have hk : k ≡ k' [MOD s] := Nat.ModEq.cancel_right_of_coprime hgcd em
    have : k = k' := by
      unfold Nat.ModEq at hk
      rwa [Nat.mod_eq_of_lt hp.2, Nat.mod_eq_of_lt hp'.2] at hk
    rw [eq, this]
  have himg : S.image (φ u s) = range (6 * s) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨⟨q, k⟩, hp, rfl⟩ := mem_image.mp hx
      simp only [hS, mem_product, mem_range] at hp
      have hr : k * u % s < s := Nat.mod_lt _ hspos
      simp only [φ, mem_range]
      nlinarith
    · rw [card_image_of_injOn hinj, hS, card_product]; simp
  have hSmem : ∀ p : ℕ × ℕ, p ∈ S ↔ p.1 < 6 ∧ p.2 < s := by
    intro p; simp [hS]
  apply transfer S (Tg u v) (φ u s) hinj himg
  · -- each cell lies in its tile
    rintro ⟨q, k⟩ hp
    rw [hSmem] at hp
    simp only [Tg]
    split_ifs with hc
    · exact tri_self _ _ _ (by omega) hc.2
    · exact pair_self _ _ _ _ _ (by omega) (by simp only [bS]; omega)
  · -- tiles stay in the grid
    rintro ⟨q, k⟩ hp p' hp'
    rw [hSmem] at hp ⊢
    simp only [Tg] at hp'
    split_ifs at hp' with hc
    · have := (triT_key _ _ _ hp').1
      omega
    · have := (pairT_key _ _ _ _ _ hp').1
      simp only [bS] at this
      omega
  · -- every element of a tile has the same tile
    rintro ⟨q, k⟩ hp ⟨q', k'⟩ hp'
    rw [hSmem] at hp
    simp only [Tg] at hp' ⊢
    split_ifs at hp' with hc
    · obtain ⟨hk, hkey⟩ := triT_key _ _ _ hp'
      simp only at hk hkey
      rw [if_pos ⟨hc.1, hk.1⟩, if_pos hc, show q' - q' % 2 = q - q % 2 by omega]
      unfold triOf at hkey ⊢
      exact hkey
    · obtain ⟨hk, hkey⟩ := pairT_key _ _ _ _ _ hp'
      simp only [bS] at hk hkey
      have hc' : ¬ ((u + v) % 2 = 1 ∧ k' < 3) := by omega
      have hb : k' - (k' + (u + v) % 2) % 2 = k - (k + (u + v) % 2) % 2 := by omega
      rw [if_neg hc', if_neg hc]
      simp only [bS]
      simp only [hb, show q' - q' % 3 = q - q % 3 by omega]
      unfold pairOf at hkey ⊢
      exact hkey
  · -- tiles are historic
    rintro ⟨q, k⟩ hp
    rw [hSmem] at hp
    simp only [Tg]
    split_ifs with hc
    · -- triple
      have huv' : u < v := by omega
      have h1u : u % s = u := Nat.mod_eq_of_lt (by omega)
      have h2u : 2 * u % s = 2 * u := Nat.mod_eq_of_lt (by omega)
      unfold triOf
      generalize decide (((q - (q - q % 2)) = 0 ∧ k < 2) ∨ ((q - (q - q % 2)) = 1 ∧ k = 0)) = j
      generalize q - q % 2 = t
      cases j
      · simp only [triT, Bool.false_eq_true, if_false, image_insert, image_singleton, φ, h1u,
          h2u, add_mul, one_mul]
        generalize t * s = X
        refine ⟨X + 2 * u, X + s + u, X + s + 2 * u, by omega, by omega, ?_, ?_⟩
        · ext a; simp only [mem_insert, mem_singleton]
        · exact gaps _ _ _ _ (by omega)
      · simp only [triT, if_true, image_insert, image_singleton, φ, h1u, zero_mul,
          Nat.zero_mod, add_zero, add_mul, one_mul]
        generalize t * s = X
        refine ⟨X, X + u, X + s, by omega, by omega, ?_, ?_⟩
        · ext a; simp only [mem_insert, mem_singleton]
        · exact gaps _ _ _ _ (by omega)
    · -- pair
      unfold pairOf
      generalize bS ((u + v) % 2) k = b
      generalize decide ((q - (q - q % 3)) = 0 ∨ ((q - (q - q % 3)) = 1 ∧
        (k = b ↔ decide (b * u % (u + v) < v) = true))) = j
      generalize q - q % 3 = t
      have hcl : b * u % s < s := Nat.mod_lt _ hspos
      have hn := cnext u v b hu hv
      rw [← hs] at hn
      obtain ⟨hn1, hn2⟩ := hn
      by_cases hβ : b * u % (u + v) < v
      · rw [decide_eq_true hβ]
        have hβs : b * u % s < v := hβ
        cases j
        · simp only [pairT, image_insert, image_singleton, φ]
          rw [hn1 hβs]
          simp only [add_mul, one_mul]
          generalize b * u % s = c at hβs hcl ⊢
          generalize t * s = X
          refine ⟨X + (u + v) + (c + u), X + 2 * (u + v) + c, X + 2 * (u + v) + (c + u),
            by omega, by omega, ?_, ?_⟩
          · ext a; simp only [mem_insert, mem_singleton] <;> omega
          · exact gaps _ _ _ _ (by omega)
        · simp only [pairT, image_insert, image_singleton, φ]
          rw [hn1 hβs]
          simp only [add_mul, one_mul]
          generalize b * u % s = c at hβs hcl ⊢
          generalize t * s = X
          refine ⟨X + c, X + (c + u), X + (u + v) + c, by omega, by omega, ?_, ?_⟩
          · ext a; simp only [mem_insert, mem_singleton] <;> omega
          · exact gaps _ _ _ _ (by omega)
      · have hβ' : v ≤ b * u % (u + v) := by omega
        rw [decide_eq_false hβ]
        have hβs : v ≤ b * u % s := hβ'
        cases j
        · simp only [pairT, image_insert, image_singleton, φ]
          rw [hn2 hβs]
          simp only [add_mul, one_mul]
          generalize b * u % s = c at hβs hcl ⊢
          generalize t * s = X
          refine ⟨X + (u + v) + c, X + 2 * (u + v) + (c - v), X + 2 * (u + v) + c,
            by omega, by omega, ?_, ?_⟩
          · ext a; simp only [mem_insert, mem_singleton] <;> omega
          · exact gaps _ _ _ _ (by omega)
        · simp only [pairT, image_insert, image_singleton, φ]
          rw [hn2 hβs]
          simp only [add_mul, one_mul]
          generalize b * u % s = c at hβs hcl ⊢
          generalize t * s = X
          refine ⟨X + (c - v), X + c, X + (u + v) + (c - v), by omega, by omega, ?_, ?_⟩
          · ext a; simp only [mem_insert, mem_singleton] <;> omega
          · exact gaps _ _ _ _ (by omega)

theorem sol : ∀ u v : ℕ, 0 < u → 0 < v → ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (Finset ℕ),
      (∀ T ∈ P, IsHistoric u v T) ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      P.biUnion id = Finset.range (n + 1) := by
  intro u v hu hv
  have hg : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left v hu
  have hcop : Nat.Coprime (u / Nat.gcd u v) (v / Nat.gcd u v) := Nat.coprime_div_gcd_div_gcd hg
  have hu' : 0 < u / Nat.gcd u v := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
  have hv' : 0 < v / Nat.gcd u v := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)) hg
  have hT : ∃ N T, 1 < N ∧ LT (u / Nat.gcd u v) (v / Nat.gcd u v) N T := by
    rcases le_total (u / Nat.gcd u v) (v / Nat.gcd u v) with h | h
    · obtain ⟨T, hT⟩ := core _ _ hu' h hcop
      exact ⟨_, T, by omega, hT⟩
    · obtain ⟨T, hT⟩ := core _ _ hv' h hcop.symm
      exact ⟨_, T, by omega, LT_swap hT⟩
  obtain ⟨N, T, hN, hT⟩ := hT
  have h2 := scale hg hT
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left u v), Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)]
    at h2
  exact final (by nlinarith) h2

end OMA.P_mo_70501

theorem OMA.solution : type_of% @OMA.S_mo_70501.main := by
  exact OMA.P_mo_70501.sol

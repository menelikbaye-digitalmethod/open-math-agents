import OMAStatements.S_mo_422317
import Mathlib

namespace OMA.P_mo_422317

open OMA.S_mo_422317

variable {G : Type} [AddCommGroup G]

/-- The subgroup `m • K = {m • k | k ∈ K}`. -/
def smulSub (m : ℕ) (K : AddSubgroup G) : AddSubgroup G := K.map (smulAddHom ℕ G m)

lemma mem_smulSub {m : ℕ} {K : AddSubgroup G} {z : G} :
    z ∈ smulSub m K ↔ ∃ k ∈ K, m • k = z := by
  simp [smulSub, smulAddHom_apply]

/-- Helper for A: every element of `L` of finite `p`-power order has infinite height in `L`. -/
lemma height_aux (p : ℕ) (L : AddSubgroup G)
    (h : ∀ x ∈ L, p • x = 0 → ∀ m : ℕ, x ∈ smulSub (p ^ m) L) :
    ∀ k : ℕ, ∀ x ∈ L, p ^ k • x = 0 → ∀ m : ℕ, x ∈ smulSub (p ^ m) L := by
  intro k
  induction k with
  | zero =>
    intro x _ hx m
    simp only [pow_zero, one_smul] at hx
    subst hx
    exact (smulSub (p ^ m) L).zero_mem
  | succ k ih =>
    intro x hxL hx m
    have hpx : p ^ k • (p • x) = 0 := by rw [smul_smul, ← pow_succ]; exact hx
    obtain ⟨z, hzL, hz⟩ := mem_smulSub.mp (ih (p • x) (L.nsmul_mem hxL p) hpx (m + 1))
    have hyL : x - p ^ m • z ∈ L := L.sub_mem hxL (L.nsmul_mem hzL _)
    have hy : p • (x - p ^ m • z) = 0 := by
      rw [smul_sub, smul_smul, ← pow_succ', hz, sub_self]
    obtain ⟨z', hz'L, hz'⟩ := mem_smulSub.mp (h _ hyL hy m)
    refine mem_smulSub.mpr ⟨z + z', L.add_mem hzL hz'L, ?_⟩
    rw [smul_add, hz']
    abel

/-- Helper for E, with the needed positivity of `p`. -/
lemma closure_finite_of_pos (p : ℕ) (hp : 0 < p) (hG : IsAddPGroup p G) (F : Set G)
    (hF : F.Finite) : (AddSubgroup.closure F : Set G).Finite := by
  have : AddGroup.FG (AddSubgroup.closure F) :=
    (AddGroup.fg_iff_addSubgroup_fg _).mpr ⟨hF.toFinset, by simp⟩
  have hT : IsAddTorsion (AddSubgroup.closure F) := by
    intro g
    obtain ⟨k, hk⟩ := hG (g : G)
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos hp k, ?_⟩
    ext
    simpa using hk
  have := AddCommGroup.finite_of_fg_isAddTorsion _ hT
  exact Set.toFinite _

/-- LEMMA A. In a reduced `p`-group, a subgroup all of whose elements of order dividing `p` have
infinite height inside it is trivial (it is divisible). -/
lemma eq_bot_of_socle (p : ℕ) (hp : p.Prime) (hG : IsAddPGroup p G) (hR : IsReduced G)
    (L : AddSubgroup G) (h : ∀ x ∈ L, p • x = 0 → ∀ m : ℕ, x ∈ smulSub (p ^ m) L) :
    L = ⊥ := by
  have hall : ∀ x ∈ L, ∀ m : ℕ, x ∈ smulSub (p ^ m) L := by
    intro x hx m
    obtain ⟨k, hk⟩ := hG x
    exact height_aux p L h k x hx hk m
  apply hR
  intro y hy n hn
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨k, hk⟩ := hG y
  obtain ⟨w, hwL, hw⟩ := mem_smulSub.mp (hall y hy (a + k))
  set z := p ^ k • w with hzdef
  have hzL : z ∈ L := L.nsmul_mem hwL _
  have hza : p ^ a • z = y := by rw [hzdef, smul_smul, ← pow_add, hw]
  obtain ⟨j, hj⟩ := hG z
  have hj1 : p ^ (j + 1) • z = 0 := by rw [pow_succ', mul_smul, hj, smul_zero]
  have hcop : Nat.Coprime b (p ^ (j + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb))
  have h1 : 1 < p ^ (j + 1) := Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
  refine ⟨c • z, L.nsmul_mem hzL _, ?_⟩
  have hbc : (b * c) • z = z := by
    rw [← Nat.div_add_mod (b * c) (p ^ (j + 1)), hc, add_smul, mul_comm, mul_smul, hj1,
      smul_zero, zero_add, one_smul]
  rw [smul_smul, mul_assoc, ← smul_smul, hbc, hza]

/-- LEMMA B. A subgroup of bounded exponent with finite socle is finite. -/
lemma finite_of_socle (p : ℕ) (hp : p.Prime) (K : AddSubgroup G) (N : ℕ)
    (hN : ∀ k ∈ K, p ^ N • k = 0) (hS : Set.Finite {x | x ∈ K ∧ p • x = 0}) :
    (K : Set G).Finite := by
  classical
  induction N generalizing K with
  | zero =>
    apply (Set.finite_singleton (0 : G)).subset
    intro k hk
    have := hN k hk
    simp only [pow_zero, one_smul] at this
    simp [this]
  | succ N ih =>
    have hK' : ((smulSub p K : AddSubgroup G) : Set G).Finite := by
      apply ih
      · intro y hy
        obtain ⟨k, hk, rfl⟩ := mem_smulSub.mp hy
        rw [smul_smul, ← pow_succ]
        exact hN k hk
      · apply hS.subset
        rintro y ⟨hy, hy0⟩
        obtain ⟨k, hk, rfl⟩ := mem_smulSub.mp hy
        exact ⟨K.nsmul_mem hk p, hy0⟩
    let g : G → G := fun y => if hy : ∃ k ∈ K, p • k = y then hy.choose else 0
    have hg : ∀ y ∈ smulSub p K, g y ∈ K ∧ p • g y = y := by
      intro y hy
      have hy' := mem_smulSub.mp hy
      simp only [g, dif_pos hy']
      exact hy'.choose_spec
    apply (((hK'.image g).prod hS).image (fun q : G × G => q.1 + q.2)).subset
    intro k hk
    have hpk : p • k ∈ smulSub p K := mem_smulSub.mpr ⟨k, hk, rfl⟩
    obtain ⟨hgK, hgp⟩ := hg _ hpk
    refine ⟨(g (p • k), k - g (p • k)), ⟨⟨p • k, hpk, rfl⟩, ?_, ?_⟩, ?_⟩
    · exact K.sub_mem hk hgK
    · simp only
      rw [smul_sub, hgp, sub_self]
    · simp

lemma smulSub_anti (p : ℕ) (K : AddSubgroup G) {n m : ℕ} (h : n ≤ m) :
    smulSub (p ^ m) K ≤ smulSub (p ^ n) K := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := mem_smulSub.1 hx
  refine mem_smulSub.2 ⟨p ^ (m - n) • k, K.nsmul_mem hk _, ?_⟩
  rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' h]

lemma smulSub_add (p : ℕ) (K : AddSubgroup G) (m N : ℕ) {x : G}
    (hx : x ∈ smulSub (p ^ (m + N)) K) : x ∈ smulSub (p ^ m) (smulSub (p ^ N) K) := by
  obtain ⟨k, hk, rfl⟩ := mem_smulSub.1 hx
  refine mem_smulSub.2 ⟨p ^ N • k, mem_smulSub.2 ⟨k, hk, rfl⟩, ?_⟩
  rw [← mul_smul, ← pow_add]

/-- LEMMA C. An infinite subgroup `K` of a reduced `p`-group has, for each finite subgroup
`S ≤ K`, an element `y` with `p^(n+1) • y = 0` and `p^n • y ∉ S ⊔ p^(n+1) K`. -/
lemma exists_gen (p : ℕ) (hp : p.Prime) (hG : IsAddPGroup p G) (hR : IsReduced G)
    (K : AddSubgroup G) (hK : (K : Set G).Infinite) (S : AddSubgroup G)
    (hS : (S : Set G).Finite) (hSK : S ≤ K) :
    ∃ n : ℕ, ∃ y ∈ K, p ^ (n + 1) • y = 0 ∧ p ^ n • y ∉ S ⊔ smulSub (p ^ (n + 1)) K := by
  classical
  by_contra hcon
  push Not at hcon
  set T : ℕ → AddSubgroup G := fun n => smulSub (p ^ n) K with hTdef
  -- step (1) reformulated
  have H1 : ∀ n, ∀ x ∈ T n, p • x = 0 → x ∈ S ⊔ T (n + 1) := by
    intro n x hx hpx
    obtain ⟨y, hy, rfl⟩ := mem_smulSub.1 hx
    refine hcon n y hy ?_
    rw [pow_succ', mul_smul, hpx]
  -- step (2)
  set c : ℕ → ℕ := fun n => ((S : Set G) ∩ (T n : Set G)).ncard with hc
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, c N ≤ c n := by
    have hex : ∃ k, ∃ n, c n = k := ⟨c 0, 0, rfl⟩
    obtain ⟨N, hN⟩ := Nat.find_spec hex
    refine ⟨N, fun n => ?_⟩
    rw [hN]
    exact Nat.find_min' hex ⟨n, rfl⟩
  have hsub : ∀ {n m : ℕ}, n ≤ m → (S : Set G) ∩ (T m : Set G) ⊆ (S : Set G) ∩ (T n : Set G) :=
    fun h => Set.inter_subset_inter_right _ (smulSub_anti p K h)
  have hstab : ∀ n, N ≤ n → (S : Set G) ∩ (T (n + 1) : Set G) = (S : Set G) ∩ (T n : Set G) := by
    intro n hn
    refine Set.eq_of_subset_of_ncard_le (hsub (Nat.le_succ n)) ?_ (hS.subset Set.inter_subset_left)
    calc c n ≤ c N := Set.ncard_le_ncard (hsub hn) (hS.subset Set.inter_subset_left)
      _ ≤ c (n + 1) := hN _
  -- step (3)
  have H3 : ∀ n, N ≤ n → ∀ x ∈ T n, p • x = 0 → x ∈ T (n + 1) := by
    intro n hn x hx hpx
    obtain ⟨s, hs, t, ht, rfl⟩ := AddSubgroup.mem_sup.1 (H1 n x hx hpx)
    have hsn : s ∈ T n := by
      have : s = (s + t) - t := by abel
      rw [this]
      exact (T n).sub_mem hx (smulSub_anti p K (Nat.le_succ n) ht)
    have : s ∈ (S : Set G) ∩ (T (n + 1) : Set G) := by
      rw [hstab n hn]; exact ⟨hs, hsn⟩
    exact (T (n + 1)).add_mem this.2 ht
  have H3' : ∀ m, ∀ x ∈ T N, p • x = 0 → x ∈ T (m + N) := by
    intro m
    induction m with
    | zero => intro x hx _; simpa using hx
    | succ m ih =>
      intro x hx hpx
      have := H3 (m + N) (Nat.le_add_left _ _) x (ih x hx hpx) hpx
      rwa [show m + N + 1 = m + 1 + N by omega] at this
  -- step (4)
  have hbot : T N = ⊥ := by
    refine eq_bot_of_socle p hp hG hR (T N) ?_
    intro x hx hpx m
    exact smulSub_add p K m N (H3' m x hx hpx)
  have hexp : ∀ k ∈ K, p ^ N • k = 0 := by
    intro k hk
    have : p ^ N • k ∈ T N := mem_smulSub.2 ⟨k, hk, rfl⟩
    rw [hbot] at this
    exact (AddSubgroup.mem_bot).1 this
  -- step (5)
  set V : ℕ → Set G := fun n => {x | x ∈ T n ∧ p • x = 0} with hV
  have hstep : ∀ n, (V (n + 1)).Finite → (V n).Finite := by
    intro n hfin
    set F : G → Set G := fun s => {x | x ∈ V n ∧ x - s ∈ T (n + 1)} with hF
    have hcover : V n ⊆ ⋃ s ∈ (S : Set G), F s := by
      intro x hx
      obtain ⟨s, hs, t, ht, hst⟩ := AddSubgroup.mem_sup.1 (H1 n x hx.1 hx.2)
      refine Set.mem_biUnion hs ⟨hx, ?_⟩
      have : x - s = t := by rw [← hst]; abel
      rw [this]; exact ht
    refine Set.Finite.subset (Set.Finite.biUnion hS fun s _ => ?_) hcover
    rcases (F s).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; exact Set.finite_empty
    · refine (hfin.image (fun v => x0 + v)).subset ?_
      intro x hx
      refine ⟨x - x0, ⟨?_, ?_⟩, by abel⟩
      · have : x - x0 = (x - s) - (x0 - s) := by abel
        rw [this]; exact (T (n + 1)).sub_mem hx.2 hx0.2
      · rw [smul_sub, hx.1.2, hx0.1.2, sub_zero]
  have hVN : (V N).Finite := by
    refine (Set.finite_singleton (0 : G)).subset ?_
    intro x hx
    have := hx.1
    rw [hbot] at this
    exact (AddSubgroup.mem_bot).1 this
  have hall : ∀ d n, n + d = N → (V n).Finite := by
    intro d
    induction d with
    | zero => intro n hn; simp only [Nat.add_zero] at hn; subst hn; exact hVN
    | succ d ih => intro n hn; exact hstep n (ih (n + 1) (by omega))
  have hsoc : Set.Finite {x | x ∈ K ∧ p • x = 0} := by
    refine (hall N 0 (by simp)).subset ?_
    intro x hx
    exact ⟨mem_smulSub.2 ⟨x, hx.1, by simp⟩, hx.2⟩
  exact hK (finite_of_socle p hp K N hexp hsoc)


lemma last_out (A : AddSubgroup G) (p : ℕ) (g : G) (hg : g ∉ A) :
    ∀ N : ℕ, p ^ N • g ∈ A → ∃ k : ℕ, p ^ k • g ∉ A ∧ p ^ (k + 1) • g ∈ A := by
  intro N
  induction N with
  | zero => intro h; simp at h; exact absurd h hg
  | succ N ih =>
    intro h
    by_cases h' : p ^ N • g ∈ A
    · exact ih h'
    · exact ⟨N, h', h⟩
/-- LEMMA D. If `y ∈ K`, `p^(n+1) • y = 0`, and `T` with `p^(n+1) K ≤ T ≤ K` misses `p^n • y`,
then `⟨y⟩` has a complement in `K` containing `T`. -/
lemma exists_compl (p : ℕ) (hp : p.Prime) (K T : AddSubgroup G) (n : ℕ) (y : G)
    (hy : y ∈ K) (hy0 : p ^ (n + 1) • y = 0) (hT : T ≤ K)
    (hTp : smulSub (p ^ (n + 1)) K ≤ T) (hx : p ^ n • y ∉ T) :
    ∃ M : AddSubgroup G, T ≤ M ∧ M ≤ K ∧ Disjoint (AddSubgroup.zmultiples y) M ∧
      AddSubgroup.zmultiples y ⊔ M = K := by
  classical
  set x := p ^ n • y with hxdef
  have hpx : p • x = 0 := by rw [hxdef, smul_smul, ← pow_succ']; exact hy0
  have hxZ : x ∈ AddSubgroup.zmultiples y := AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples y) _
  obtain ⟨M, hTM, hMmax⟩ := zorn_le_nonempty₀ {M : AddSubgroup G | T ≤ M ∧ M ≤ K ∧ x ∉ M} (by
    intro c hc hchain N hN
    refine ⟨sSup c, ⟨le_trans (hc hN).1 (le_sSup hN), sSup_le fun M hM => (hc hM).2.1, ?_⟩,
      fun z hz => le_sSup hz⟩
    intro hxs
    obtain ⟨M, hM, hxM⟩ := (AddSubgroup.mem_sSup_of_directedOn ⟨N, hN⟩ hchain.directedOn).mp hxs
    exact (hc hM).2.2 hxM) T ⟨le_rfl, hT, hx⟩
  obtain ⟨⟨_, hMK, hxM⟩, hmax⟩ := hMmax
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdiv : ∀ b : ℤ, b • x ∈ M → (p : ℤ) ∣ b := by
    intro b hb
    by_contra hnd
    have hcop : IsCoprime (p : ℤ) b := (Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr hnd
    obtain ⟨u, v, huv⟩ := hcop
    apply hxM
    have : x = u • ((p : ℤ) • x) + v • (b • x) := by
      rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]
    rw [this, natCast_zsmul, hpx, smul_zero, zero_add]
    exact M.zsmul_mem hb v
  have hord : addOrderOf y = p ^ (n + 1) := by
    have := Fact.mk hp
    apply addOrderOf_eq_prime_pow
    · intro h0; apply hx; rw [hxdef, h0]; exact T.zero_mem
    · exact hy0
  have hzero : ∀ w ∈ AddSubgroup.zmultiples y, w ∈ M → w = 0 := by
    intro w hwZ hwM
    by_contra hw0
    obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hwZ
    obtain ⟨k, hk1, hk2⟩ := last_out ⊥ p (c • y) (by simpa using hw0) (n + 1)
      (by rw [AddSubgroup.mem_bot, smul_comm, hy0, smul_zero])
    simp only [AddSubgroup.mem_bot] at hk1 hk2
    have hz : p ^ k • c • y = ((p : ℤ) ^ k * c) • y := by
      rw [mul_smul, show ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]
    rw [hz] at hk1
    have hpd : (p : ℤ) ^ (n + 1) ∣ (p : ℤ) * ((p : ℤ) ^ k * c) := by
      have := (addOrderOf_dvd_iff_zsmul_eq_zero (x := y) (i := (p : ℤ) * ((p : ℤ) ^ k * c))).mpr
        (by rw [show (p : ℤ) * ((p : ℤ) ^ k * c) = ((p ^ (k + 1) : ℕ) : ℤ) * c by push_cast; ring,
          mul_smul, natCast_zsmul]; exact hk2)
      rw [hord] at this; exact_mod_cast this
    rw [pow_succ'] at hpd
    obtain ⟨b, hb⟩ := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hpd
    have hbx : ((p : ℤ) ^ k * c) • y = b • x := by
      rw [hb, mul_comm, mul_smul, hxdef, show ((p : ℤ) ^ n) = ((p ^ n : ℕ) : ℤ) by push_cast; rfl,
        natCast_zsmul]
    have hbM : b • x ∈ M := by rw [← hbx, ← hz]; exact M.nsmul_mem hwM _
    obtain ⟨t, rfl⟩ := hdiv b hbM
    apply hk1
    rw [hbx, mul_comm, mul_smul, natCast_zsmul, hpx, smul_zero]
  have hstep : ∀ g ∈ K, g ∉ AddSubgroup.zmultiples y ⊔ M → p • g ∈ AddSubgroup.zmultiples y ⊔ M →
      False := by
    intro g hgK hg hpg
    obtain ⟨w, hw, m, hm, hwm⟩ := AddSubgroup.mem_sup.mp hpg
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    have hax : a • x ∈ M := by
      have h1 : p ^ (n + 1) • g ∈ M := hTM (hTp (mem_smulSub.mpr ⟨g, hgK, rfl⟩))
      have h2 : a • x = p ^ (n + 1) • g - p ^ n • m := by
        rw [pow_succ, mul_smul, ← hwm, smul_add, add_sub_cancel_right, hxdef, smul_comm]
      rw [h2]; exact M.sub_mem h1 (M.nsmul_mem hm _)
    obtain ⟨a', rfl⟩ := hdiv a hax
    have hpa : p • (a' • y) = ((p : ℤ) * a') • y := by rw [mul_smul, natCast_zsmul]
    have hpg' : p • (g - a' • y) = m := by
      rw [smul_sub, hpa, ← hwm, add_sub_cancel_left]
    have hg'K : g - a' • y ∈ K := K.sub_mem hgK (K.zsmul_mem hy a')
    have hg' : g - a' • y ∉ AddSubgroup.zmultiples y ⊔ M := by
      intro h; apply hg
      have := AddSubgroup.add_mem _ h
        (AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples y) a'))
      simpa using this
    have hxM' : x ∈ M ⊔ AddSubgroup.zmultiples (g - a' • y) := by
      by_contra hxM'
      have hle := hmax ⟨le_trans hTM le_sup_left,
        sup_le hMK (AddSubgroup.zmultiples_le.mpr hg'K), hxM'⟩ le_sup_left
      apply hg'
      exact AddSubgroup.mem_sup_right
        (hle (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)))
    obtain ⟨m'', hm'', w', hw', hx'⟩ := AddSubgroup.mem_sup.mp hxM'
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw'
    by_cases hj : (p : ℤ) ∣ j
    · obtain ⟨t, rfl⟩ := hj
      apply hxM
      rw [← hx', mul_comm, mul_smul, natCast_zsmul, hpg']
      exact M.add_mem hm'' (M.zsmul_mem hm t)
    · have hcop : IsCoprime (p : ℤ) j := (Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr hj
      obtain ⟨u, v, huv⟩ := hcop
      apply hg'
      have : g - a' • y = u • ((p : ℤ) • (g - a' • y)) + v • (j • (g - a' • y)) := by
        rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]
      have hjx : j • (g - a' • y) = x - m'' := by rw [← hx']; abel
      rw [this, natCast_zsmul, hpg', hjx]
      exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right hm) _)
        (AddSubgroup.zsmul_mem _ (AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_left hxZ)
          (AddSubgroup.mem_sup_right hm'')) _)
  refine ⟨M, hTM, hMK, ?_, ?_⟩
  · rw [AddSubgroup.disjoint_def]; exact fun hw1 hw2 => hzero _ hw1 hw2
  · apply le_antisymm (sup_le (AddSubgroup.zmultiples_le.mpr hy) hMK)
    intro g hgK
    by_contra hg
    have hN : p ^ (n + 1) • g ∈ AddSubgroup.zmultiples y ⊔ M :=
      AddSubgroup.mem_sup_right (hTM (hTp (mem_smulSub.mpr ⟨g, hgK, rfl⟩)))
    obtain ⟨k, hk1, hk2⟩ := last_out _ p g hg (n + 1) hN
    exact hstep _ (K.nsmul_mem hgK _) hk1 (by rwa [smul_smul, ← pow_succ'])


lemma key (p : ℕ) (hp : p.Prime) (hG : IsAddPGroup p G) (hR : IsReduced G)
    (K : AddSubgroup G) (hK : (K : Set G).Infinite) (S : AddSubgroup G)
    (hS : (S : Set G).Finite) (hSK : S ≤ K) :
    ∃ y : G, ∃ K' : AddSubgroup G, y ∈ K ∧ y ≠ 0 ∧ S ≤ K' ∧ K' ≤ K ∧
      Disjoint (AddSubgroup.zmultiples y) K' ∧ AddSubgroup.zmultiples y ⊔ K' = K ∧
      (K' : Set G).Infinite := by
  obtain ⟨n, y, hyK, hy0, hyn⟩ := exists_gen p hp hG hR K hK S hS hSK
  have hTK : S ⊔ smulSub (p ^ (n + 1)) K ≤ K := sup_le hSK (by
    intro z hz; obtain ⟨k, hk, rfl⟩ := mem_smulSub.mp hz; exact K.nsmul_mem hk _)
  obtain ⟨M, hTM, hMK, hdisj, hsup⟩ := exists_compl p hp K _ n y hyK hy0 hTK le_sup_right hyn
  refine ⟨y, M, hyK, ?_, le_trans le_sup_left hTM, hMK, hdisj, hsup, ?_⟩
  · rintro rfl; exact hyn (by rw [smul_zero]; exact AddSubgroup.zero_mem _)
  · intro hMf
    have hZf : ((AddSubgroup.zmultiples y : AddSubgroup G) : Set G).Finite := by
      have := closure_finite_of_pos p hp.pos hG {y} (Set.finite_singleton y)
      rwa [← AddSubgroup.zmultiples_eq_closure] at this
    apply hK
    have hsub : (K : Set G) ⊆ (fun q : G × G => q.1 + q.2) ''
        ((AddSubgroup.zmultiples y : Set G) ×ˢ (M : Set G)) := by
      intro g hg
      rw [SetLike.mem_coe, ← hsup] at hg
      obtain ⟨a, ha, m, hm, rfl⟩ := AddSubgroup.mem_sup.mp hg
      exact ⟨(a, m), ⟨ha, hm⟩, rfl⟩
    exact ((hZf.prod hMf).image _).subset hsub


def KeyProp (G : Type) [AddCommGroup G] : Prop :=
  ∀ K : AddSubgroup G, (K : Set G).Infinite → ∀ S : AddSubgroup G,
    (S : Set G).Finite → S ≤ K →
    ∃ y : G, ∃ K' : AddSubgroup G, y ∈ K ∧ y ≠ 0 ∧ S ≤ K' ∧ K' ≤ K ∧
      Disjoint (AddSubgroup.zmultiples y) K' ∧ AddSubgroup.zmultiples y ⊔ K' = K ∧
      (K' : Set G).Infinite

/-- State of the recursion: an infinite subgroup and a finite set of generators. -/
structure St (G : Type) [AddCommGroup G] where
  K : AddSubgroup G
  F : Set G
  hK : (K : Set G).Infinite
  hF : F.Finite

lemma St.ex (hkey : KeyProp G) (hfin : ∀ F : Set G, F.Finite → (AddSubgroup.closure F : Set G).Finite)
    (x : G) (s : St G) :
    ∃ y : G, ∃ K' : AddSubgroup G, y ∈ s.K ∧ y ≠ 0 ∧
      AddSubgroup.closure (insert x s.F) ⊓ s.K ≤ K' ∧ K' ≤ s.K ∧
      Disjoint (AddSubgroup.zmultiples y) K' ∧ AddSubgroup.zmultiples y ⊔ K' = s.K ∧
      (K' : Set G).Infinite :=
  hkey s.K s.hK _ ((hfin _ (s.hF.insert x)).subset fun _ hz => (AddSubgroup.mem_inf.mp hz).1)
    inf_le_right

noncomputable def St.y (hkey : KeyProp G)
    (hfin : ∀ F : Set G, F.Finite → (AddSubgroup.closure F : Set G).Finite) (x : G) (s : St G) : G :=
  Classical.choose (St.ex hkey hfin x s)

noncomputable def St.K' (hkey : KeyProp G)
    (hfin : ∀ F : Set G, F.Finite → (AddSubgroup.closure F : Set G).Finite) (x : G) (s : St G) :
    AddSubgroup G :=
  Classical.choose (Classical.choose_spec (St.ex hkey hfin x s))

lemma St.spec (hkey : KeyProp G)
    (hfin : ∀ F : Set G, F.Finite → (AddSubgroup.closure F : Set G).Finite) (x : G) (s : St G) :
    St.y hkey hfin x s ∈ s.K ∧ St.y hkey hfin x s ≠ 0 ∧
      AddSubgroup.closure (insert x s.F) ⊓ s.K ≤ St.K' hkey hfin x s ∧
      St.K' hkey hfin x s ≤ s.K ∧
      Disjoint (AddSubgroup.zmultiples (St.y hkey hfin x s)) (St.K' hkey hfin x s) ∧
      AddSubgroup.zmultiples (St.y hkey hfin x s) ⊔ St.K' hkey hfin x s = s.K ∧
      (St.K' hkey hfin x s : Set G).Infinite :=
  Classical.choose_spec (Classical.choose_spec (St.ex hkey hfin x s))

noncomputable def St.next (hkey : KeyProp G)
    (hfin : ∀ F : Set G, F.Finite → (AddSubgroup.closure F : Set G).Finite) (x : G) (s : St G) :
    St G :=
  ⟨St.K' hkey hfin x s, insert (St.y hkey hfin x s) (insert x s.F),
    (St.spec hkey hfin x s).2.2.2.2.2.2, (s.hF.insert x).insert _⟩

noncomputable def stSeq [Infinite G] (hkey : KeyProp G)
    (hfin : ∀ F : Set G, F.Finite → (AddSubgroup.closure F : Set G).Finite) (g : ℕ → G) :
    ℕ → St G
  | 0 => ⟨⊤, ∅, by simpa using Set.infinite_univ (α := G), Set.finite_empty⟩
  | n+1 => St.next hkey hfin (g n) (stSeq hkey hfin g n)

lemma isInternal_of_toInt {ι : Type} [DecidableEq ι] (H : ι → AddSubgroup G)
    (h : DirectSum.IsInternal (fun i => AddSubgroup.toIntSubmodule (H i))) :
    DirectSum.IsInternal H := h

lemma lat_indep {α : Type*} [CompleteLattice α] [IsModularLattice α] [IsCompactlyGenerated α]
    (C K : ℕ → α) (hd : ∀ n, Disjoint (C n) (K (n+1))) (hs : ∀ n, C n ⊔ K (n+1) = K n) :
    iSupIndep (fun o : Option ℕ => o.elim (⨅ n, K n) C) := by
  have hanti : Antitone K := antitone_nat_of_succ_le (fun n => (hs n) ▸ le_sup_right)
  have hCK : ∀ n, C n ≤ K n := fun n => (hs n) ▸ le_sup_left
  have hD : ∀ n, Disjoint ((Finset.range n).sup C) (K n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.sup_insert, sup_comm]
      exact Disjoint.disjoint_sup_left_of_disjoint_sup_right (hd n) (by rw [hs n]; exact ih)
  intro o
  cases o with
  | none =>
    have hle : (⨆ (j) (_ : j ≠ (none : Option ℕ)), Option.elim j (⨅ n, K n) C) ≤
        ⨆ n, (Finset.range n).sup C := by
      refine iSup₂_le fun j hj => ?_
      cases j with
      | none => exact absurd rfl hj
      | some k =>
        exact le_iSup_of_le (k+1) (Finset.le_sup (f := C) (Finset.self_mem_range_succ k))
    refine Disjoint.mono_right hle ?_
    have hdir : Directed (· ≤ ·) (fun n => (Finset.range n).sup C) :=
      Monotone.directed_le fun a b h => Finset.sup_mono (Finset.range_mono h)
    rw [hdir.disjoint_iSup_right]
    intro n
    exact (hD n).symm.mono_left (iInf_le K n)
  | some i =>
    have hle : (⨆ (j) (_ : j ≠ some i), Option.elim j (⨅ n, K n) C) ≤
        K (i+1) ⊔ (Finset.range i).sup C := by
      refine iSup₂_le fun j hj => ?_
      cases j with
      | none => exact le_sup_of_le_left (iInf_le K (i+1))
      | some k =>
        have hk : k ≠ i := fun h => hj (h ▸ rfl)
        rcases lt_or_gt_of_ne hk with h | h
        · exact le_sup_of_le_right (Finset.le_sup (f := C) (Finset.mem_range.mpr h))
        · exact le_sup_of_le_left ((hCK k).trans (hanti h))
    refine Disjoint.mono_right hle ?_
    show Disjoint (C i) _
    exact Disjoint.disjoint_sup_right_of_disjoint_sup_left (hd i) (by rw [hs i]; exact (hD i).symm)

lemma lat_top {α : Type*} [Lattice α] [OrderBot α] [OrderTop α]
    (C K : ℕ → α) (hK0 : K 0 = ⊤) (hs : ∀ n, C n ⊔ K (n+1) = K n) (n : ℕ) :
    (Finset.range n).sup C ⊔ K n = ⊤ := by
  induction n with
  | zero => simp [hK0]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.sup_insert, sup_comm (C n), sup_assoc, hs n, ih]

open Classical in
lemma assemble_core [Infinite G] (g : ℕ → G) (hg : Function.Surjective g) (Y : ℕ → G)
    (K : ℕ → AddSubgroup G) (F : ℕ → Set G) (hK0 : K 0 = ⊤)
    (hd : ∀ n, Disjoint (AddSubgroup.zmultiples (Y n)) (K (n+1)))
    (hs : ∀ n, AddSubgroup.zmultiples (Y n) ⊔ K (n+1) = K n)
    (hS : ∀ n, AddSubgroup.closure (insert (g n) (F n)) ⊓ K n ≤ K (n+1))
    (hF : ∀ n, F (n+1) = insert (Y n) (insert (g n) (F n))) (hY : ∀ n, Y n ≠ 0) :
    ∃ (ι : Type) (_ : Infinite ι) (H : ι → AddSubgroup G),
      (∀ i, H i ≠ ⊥) ∧ DirectSum.IsInternal H := by
  set C : ℕ → AddSubgroup G := fun n => AddSubgroup.zmultiples (Y n) with hC
  let e := (AddSubgroup.toIntSubmodule : AddSubgroup G ≃o Submodule ℤ G)
  let B : Option ℕ → AddSubgroup G := fun o => o.elim (⨅ n, K n) C
  let A : Option ℕ → Submodule ℤ G := fun o => e (B o)
  have hanti : Antitone K := antitone_nat_of_succ_le (fun n => (hs n) ▸ le_sup_right)
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n => by
    rw [hF n]; exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  -- independence
  have hA : A = fun o : Option ℕ => o.elim (⨅ n, e (K n)) (fun n => e (C n)) := by
    funext o
    cases o with
    | none => simp [A, B]
    | some k => rfl
  have hind : iSupIndep A := by
    rw [hA]
    exact lat_indep (fun n => e (C n)) (fun n => e (K n)) (fun n => (hd n).map_orderIso e)
      (fun n => by rw [← map_sup]; exact congrArg e (hs n))
  -- generation
  have hinf : ∀ n m, AddSubgroup.closure (F n) ⊓ K n ≤ K m := by
    intro n m
    rcases le_total m n with hmn | hnm
    · exact inf_le_right.trans (hanti hmn)
    · have : AddSubgroup.closure (F n) ⊓ K n ≤ AddSubgroup.closure (F m) ⊓ K m := by
        induction m, hnm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih =>
          refine ih.trans (le_inf ?_ ?_)
          · exact inf_le_left.trans (AddSubgroup.closure_mono (hFmono (Nat.le_succ m)))
          · exact (inf_le_inf_right _ (AddSubgroup.closure_mono (Set.subset_insert _ _))).trans
              (hS m)
      exact this.trans inf_le_right
  have hgen : iSup B = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨j, rfl⟩ := hg x
    have htop := lat_top C K hK0 hs (j+1)
    have hx : g j ∈ (Finset.range (j+1)).sup C ⊔ K (j+1) := by rw [htop]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hx
    have hacl : (Finset.range (j+1)).sup C ≤ AddSubgroup.closure (F (j+1)) := by
      refine Finset.sup_le fun i hi => ?_
      refine (AddSubgroup.zmultiples_le (G := G)).mpr (AddSubgroup.subset_closure ?_)
      have hi' : i + 1 ≤ j + 1 := Finset.mem_range.mp hi
      refine hFmono hi' ?_
      rw [hF i]; exact Set.mem_insert _ _
    have hbcl : b ∈ AddSubgroup.closure (F (j+1)) := by
      have : b = g j - a := by rw [← hab]; abel
      rw [this]
      refine sub_mem (AddSubgroup.subset_closure ?_) (hacl ha)
      rw [hF j]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hbinf : b ∈ ⨅ n, K n :=
      AddSubgroup.mem_iInf.mpr fun m => hinf (j+1) m (AddSubgroup.mem_inf.mpr ⟨hbcl, hb⟩)
    rw [← hab]
    refine add_mem ?_ ?_
    · refine (Finset.sup_le fun i _ => ?_ : (Finset.range (j+1)).sup C ≤ iSup B) ha
      exact le_iSup B (some i)
    · exact (le_iSup B none) hbinf
  have hAtop : iSup A = ⊤ := by
    show (⨆ o, e (B o)) = ⊤
    rw [← OrderIso.map_iSup, hgen, map_top]
  have hint : DirectSum.IsInternal A :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A).mpr ⟨hind, hAtop⟩
  have hint' := (DirectSum.isInternal_ne_bot_iff (A := A)).mpr hint
  refine ⟨{i // A i ≠ ⊥}, ?_, fun i => B i.1, ?_, ?_⟩
  · refine Infinite.of_injective (fun k : ℕ => (⟨some k, ?_⟩ : {i // A i ≠ ⊥})) ?_
    · intro h
      apply hY k
      have h2 : C k = ⊥ := e.injective (by rw [map_bot]; exact h)
      have : Y k ∈ C k := AddSubgroup.mem_zmultiples _
      rw [h2] at this
      exact (AddSubgroup.mem_bot.mp this)
    · intro a b hab
      simpa using congrArg Subtype.val hab
  · intro i h
    apply i.2
    show e (B i.1) = ⊥
    have h' : B i.1 = ⊥ := h
    rw [h', map_bot]
  · convert isInternal_of_toInt (fun i : {i // A i ≠ ⊥} => B i.1) hint'

open Classical in
/-- LEMMA F (assembly). -/
lemma assemble [Countable G] [Infinite G]
    (hkey : ∀ K : AddSubgroup G, (K : Set G).Infinite → ∀ S : AddSubgroup G,
      (S : Set G).Finite → S ≤ K →
      ∃ y : G, ∃ K' : AddSubgroup G, y ∈ K ∧ y ≠ 0 ∧ S ≤ K' ∧ K' ≤ K ∧
        Disjoint (AddSubgroup.zmultiples y) K' ∧ AddSubgroup.zmultiples y ⊔ K' = K ∧
        (K' : Set G).Infinite)
    (hfin : ∀ F : Set G, F.Finite → (AddSubgroup.closure F : Set G).Finite) :
    ∃ (ι : Type) (_ : Infinite ι) (H : ι → AddSubgroup G),
      (∀ i, H i ≠ ⊥) ∧ DirectSum.IsInternal H := by
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  have hk : KeyProp G := hkey
  let Q := stSeq hk hfin g
  refine assemble_core g hg (fun n => St.y hk hfin (g n) (Q n)) (fun n => (Q n).K)
    (fun n => (Q n).F) rfl (fun n => (St.spec hk hfin (g n) (Q n)).2.2.2.2.1)
    (fun n => (St.spec hk hfin (g n) (Q n)).2.2.2.2.2.1)
    (fun n => (St.spec hk hfin (g n) (Q n)).2.2.1) (fun n => rfl)
    (fun n => (St.spec hk hfin (g n) (Q n)).2.1)

end OMA.P_mo_422317

open OMA.P_mo_422317 in
theorem OMA.solution : type_of% @OMA.S_mo_422317.main := by
  intro p G _ _ _ hp hG hR
  exact assemble (fun K hK S hS hSK => key p hp hG hR K hK S hS hSK)
    (fun F hF => closure_finite_of_pos p hp.pos hG F hF)

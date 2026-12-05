import FormalConjectures.ErdosProblems.«707»

/-!
# Erdős Problem 707: Singer Construction

For a finite field `F` of size `q` and a cubic extension `K / F`, let `g` generate `Kˣ` and
`n = q^2 + q + 1`. The subgroup `Fˣ ≤ Kˣ` equals `⟨g^n⟩`, so `g^i` and `g^j` are `F`-proportional
iff `i ≡ j (mod n)`. For any `F`-plane `W ⊂ K` and any `c ∈ Kˣ \ Fˣ`, the intersection
`W ∩ c⁻¹ W` is a line (`finrank = 1`), since `deg(minpoly F c) = 3` prevents `W` from being
`c`-stable. Taking `B = {i < n | g^i ∈ W}` yields a perfect difference set modulo `n` of size
`q + 1`.
-/

open Module Submodule

theorem OMA.solution : type_of% @Erdos707.erdos_707.variants.singer_construction := by
  classical
  rintro _ ⟨r, k, hr, hk, rfl⟩
  have : Fact r.Prime := ⟨Nat.prime_iff.2 hr⟩
  let F := GaloisField r k
  let K := FiniteField.Extension F r 3
  have h3 : finrank F K = 3 := FiniteField.finrank_extension F r 3
  have hqcard : Nat.card F = r ^ k := GaloisField.card r k hk.ne'
  set q := r ^ k
  have hq2 : 2 ≤ q := hqcard ▸ Finite.one_lt_card
  set n := q ^ 2 + q + 1
  have hnpos : 0 < n := by positivity
  have : NeZero n := ⟨hnpos.ne'⟩
  have hKunits : Nat.card Kˣ = (q - 1) * n := by
    have hKcard : Nat.card K = q ^ 3 := by rw [← hqcard, ← h3]; exact natCard_eq_pow_finrank
    rw [Nat.card_units, hKcard]
    have h1 : 1 ≤ q ^ 3 := one_le_pow₀ (by omega)
    zify [show 1 ≤ q by omega, h1]; dsimp [n]; ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have hord : orderOf g = (q - 1) * n := by
    rw [orderOf_eq_card_of_forall_mem_powers hg, hKunits]
  let ι : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  have hιinj : Function.Injective ι := fun _ _ h =>
    Units.ext ((algebraMap F K).injective (congrArg Units.val h))
  let H : Subgroup Kˣ := ι.range
  have hH : H = Subgroup.zpowers (g ^ n) := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (hg (ι a))
      have h1 : g ^ (i * (q - 1)) = 1 := by
        rw [pow_mul, hi, ← map_pow, ← hqcard, ← Nat.card_units (α := F),
          orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_natCard (x := a)), map_one]
      have hdvd : n ∣ i := by
        have h2 := orderOf_dvd_of_pow_eq_one h1
        rw [hord, mul_comm i] at h2
        exact Nat.dvd_of_mul_dvd_mul_left (by omega) h2
      obtain ⟨m, rfl⟩ := hdvd
      exact ⟨(m : ℤ), by simp [← hi, pow_mul]⟩
    · have hHcard : Nat.card H = Nat.card Fˣ :=
        Nat.card_congr (Equiv.ofInjective ι hιinj).symm
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hnpos.ne' (hord ▸ dvd_mul_left n (q - 1)),
        hord, Nat.mul_div_cancel _ hnpos, hHcard, Nat.card_units, hqcard]
  have hmemH (z : ℤ) : g ^ z ∈ H ↔ (z : ZMod n) = 0 := by
    rw [hH, Subgroup.mem_zpowers_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨m, hm⟩
      have h1 : g ^ (z - (n : ℤ) * m) = 1 := by
        rw [zpow_sub, zpow_mul, zpow_natCast, hm, mul_inv_cancel]
      have h2 : (n : ℤ) ∣ z - (n : ℤ) * m :=
        dvd_trans (by exact_mod_cast dvd_mul_left n (q - 1))
          (hord ▸ orderOf_dvd_iff_zpow_eq_one.2 h1)
      simpa using dvd_add h2 (dvd_mul_right (n : ℤ) m)
    · rintro ⟨m, rfl⟩
      exact ⟨m, by rw [← zpow_natCast, ← zpow_mul]⟩
  let γ (i : ℤ) : K := (g ^ i : Kˣ)
  have hγmul (i j : ℤ) : γ i * γ j = γ (i + j) := by simp only [γ, ← Units.val_mul, zpow_add]
  have hprop (i j : ℤ) (a : F) (ha : γ j = a • γ i) : (j : ZMod n) = (i : ZMod n) := by
    have ha0 : a ≠ 0 := by rintro rfl; simp only [zero_smul] at ha; exact (g ^ j).ne_zero ha
    have hgj : g ^ (j - i) = ι (Units.mk0 a ha0) := Units.ext <| by
      rw [zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val]
      change γ j * (γ i)⁻¹ = _
      rw [ha, Algebra.smul_def, mul_inv_cancel_right₀ (g ^ i).ne_zero]; rfl
    have hz : ((j - i : ℤ) : ZMod n) = 0 := (hmemH _).1 ⟨_, hgj.symm⟩
    push_cast at hz; exact sub_eq_zero.1 hz
  let b := finBasisOfFinrankEq F K h3
  let W : Submodule F K := LinearMap.ker (b.coord 0)
  have hW : finrank F W = 2 := by
    have hsurj : LinearMap.range (b.coord 0) = ⊤ := eq_top_iff.2 fun a _ => ⟨a • b 0, by simp⟩
    have := LinearMap.finrank_range_add_finrank_ker (b.coord 0)
    rw [hsurj, finrank_top, finrank_self, h3] at this
    change finrank F ↥(LinearMap.ker (b.coord 0)) = 2; omega
  have hWc (c : Kˣ) (hc : c ∉ H) :
      finrank F ↥(W ⊓ W.comap (LinearMap.mulLeft F (c : K))) = 1 := by
    let M := LinearMap.mulLeft F (c : K)
    let E : K ≃ₗ[F] K := LinearEquiv.ofInjectiveEndo M (mul_right_injective₀ c.ne_zero)
    have hcomap : finrank F ↥(W.comap M) = 2 := by
      change finrank F ↥(W.comap (E : K →ₗ[F] K)) = 2
      rw [comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, hW]
    have hge1 : 1 ≤ finrank F ↥(W ⊓ W.comap M) := by
      have h1 := finrank_sup_add_finrank_inf_eq W (W.comap M)
      have h2 : finrank F ↥(W ⊔ W.comap M) ≤ 3 := (finrank_le _).trans_eq h3
      omega
    have hlt : W ⊓ W.comap M < W := by
      refine lt_of_le_of_ne inf_le_left fun heq => ?_
      have hst : ∀ w ∈ W, (c : K) * w ∈ W := fun w hw => by
        rw [← heq] at hw; exact (mem_inf.1 hw).2
      obtain ⟨⟨w, hwW⟩, hw0⟩ := finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < finrank F W)
      have hdeg : (minpoly F (c : K)).natDegree = 3 := by
        have hdvd : (minpoly F (c : K)).natDegree ∣ 3 := by
          have := minpoly.degree_dvd (IsIntegral.of_finite F (c : K)); rwa [h3] at this
        rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h1 | h3'
        · obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
          exact absurd ⟨Units.mk0 a (by rintro rfl; exact c.ne_zero (by simpa using ha.symm)),
            Units.ext ha⟩ hc
        · exact h3'
      have hli : LinearIndependent F fun i : Fin 3 => (c : K) ^ (i : ℕ) * w :=
        (hdeg ▸ linearIndependent_pow (K := F) (c : K)).map' (LinearMap.mulRight F w)
          (LinearMap.ker_eq_bot.2 (mul_left_injective₀ fun h => hw0 (Subtype.ext h)))
      have hspan : span F (Set.range fun i : Fin 3 => (c : K) ^ (i : ℕ) * w) ≤ W :=
        span_le.2 (by
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · simpa using hwW
          · simpa using hst _ hwW
          · simpa [sq, mul_assoc] using hst _ (hst _ hwW))
      have hle := finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin, hW] at hle; omega
    have := finrank_lt_finrank_of_lt hlt
    change finrank F ↥(W ⊓ W.comap M) = 1; omega
  have hWmod (i j : ℤ) (h : (j : ZMod n) = (i : ZMod n)) (hi : γ i ∈ W) : γ j ∈ W := by
    obtain ⟨a, ha⟩ := (hmemH (j - i)).2 (by push_cast; exact sub_eq_zero.2 h)
    have h1 : γ j = (a : F) • γ i := by
      rw [Algebra.smul_def]; change γ j = ((ι a : Kˣ) : K) * γ i
      rw [ha, hγmul, sub_add_cancel]
    rw [h1]; exact W.smul_mem a hi
  have hcast (a b : ℕ) (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
    have := (ZMod.natCast_eq_natCast_iff' a b n).1 h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  let B : Set ℕ := {i : ℕ | i < n ∧ γ i ∈ W}
  have hpds : IsPerfectDifferenceSet B n := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨⟨han, _⟩, ⟨hbn, _⟩, hne⟩
      exact fun h => hne (hcast a b han hbn (sub_eq_zero.1 h))
    · rintro ⟨a, b⟩ ⟨⟨han, haW⟩, ⟨hbn, hbW⟩, hne⟩ ⟨a', b'⟩ ⟨⟨han', haW'⟩, ⟨hbn', hbW'⟩, _⟩ heq
      have heq' : (a : ZMod n) - (b : ZMod n) = (a' : ZMod n) - (b' : ZMod n) := heq
      have hc : g ^ ((a : ℤ) - b) ∉ H := by
        rw [hmemH]; push_cast; exact fun h => hne (hcast a b han hbn (sub_eq_zero.1 h))
      obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (hWc _ hc).le
      have hmem (x y : ℕ) (hxW : γ x ∈ W) (hyW : γ y ∈ W)
          (hd : (x : ZMod n) - (y : ZMod n) = (a : ZMod n) - (b : ZMod n)) :
          γ y ∈ W ⊓ W.comap (LinearMap.mulLeft F (γ ((a : ℤ) - b))) := by
        refine ⟨hyW, ?_⟩
        change γ ((a : ℤ) - b) * γ y ∈ W
        rw [hγmul]
        exact hWmod x _ (by push_cast; linear_combination -hd) hxW
      obtain ⟨t, ht⟩ := hv ⟨_, hmem a b haW hbW rfl⟩
      obtain ⟨t', ht'⟩ := hv ⟨_, hmem a' b' haW' hbW' heq'.symm⟩
      have ht0 : t ≠ 0 := by
        rintro rfl; exact (g ^ (b : ℤ)).ne_zero (by simpa [γ] using (congrArg Subtype.val ht).symm)
      have hrel : γ b' = (t' * t⁻¹) • γ b := by
        have e1 : t • (v : K) = γ b := congrArg Subtype.val ht
        have e2 : t' • (v : K) = γ b' := congrArg Subtype.val ht'
        rw [← e1, ← e2, smul_smul, inv_mul_cancel_right₀ ht0]
      have hbb : b' = b := hcast b' b hbn' hbn (by exact_mod_cast hprop b b' _ hrel)
      subst hbb
      have haa : a = a' := hcast a a' han han' (by linear_combination heq')
      subst haa; rfl
    · intro x hx
      have hc : g ^ (x.val : ℤ) ∉ H := by
        rw [hmemH]; simpa [ZMod.natCast_zmod_val] using hx
      have hpos : 0 < finrank F ↥(W ⊓ W.comap (LinearMap.mulLeft F (γ x.val))) := by
        rw [hWc _ hc]; omega
      obtain ⟨⟨y, hyW, hcyW⟩, hy0⟩ := finrank_pos_iff_exists_ne_zero.1 hpos
      obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).1
        (hg (Units.mk0 y fun h => hy0 (Subtype.ext h)))
      have hjy : γ j = y := by simp only [γ, zpow_natCast, hj]; rfl
      have hcy' : γ ((x.val + j : ℕ) : ℤ) ∈ W := by rw [Nat.cast_add, ← hγmul, hjy]; exact hcyW
      have hdiff : (((x.val + j) % n : ℕ) : ZMod n) - ((j % n : ℕ) : ZMod n) = x := by
        rw [ZMod.natCast_mod, ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      exact ⟨((x.val + j) % n, j % n),
        ⟨⟨Nat.mod_lt _ hnpos, hWmod (x.val + j : ℕ) _ (by push_cast; simp) hcy'⟩,
         ⟨Nat.mod_lt _ hnpos, hWmod (j : ℕ) _ (by push_cast; simp) (hjy ▸ hyW)⟩,
         fun h => hx (by dsimp only at h; rw [← hdiff, h, sub_self])⟩, hdiff⟩
  have hfin : B.Finite := (Set.finite_Iio n).subset fun _ h => h.1
  refine ⟨B, hpds, ?_⟩
  let Bf := hfin.toFinset
  have hBf : (Bf : Set ℕ) = B := hfin.coe_toFinset
  have h1 := hpds.injOn.ncard_image
  rw [hpds.image_eq, show {x : ZMod n | x ≠ 0} = ({0} : Set (ZMod n))ᶜ by ext; simp,
    Set.ncard_compl, Set.ncard_singleton, Nat.card_zmod, ← hBf, ← Finset.coe_offDiag,
    Set.ncard_coe_finset, Finset.offDiag_card] at h1
  rw [← hBf, Set.ncard_coe_finset]
  have h2 : (Bf.card : ℤ) * Bf.card = q ^ 2 + q + Bf.card := by
    have := Nat.le_mul_self Bf.card; exact_mod_cast (by omega : Bf.card * Bf.card = q ^ 2 + q + Bf.card)
  have h3' : ((Bf.card : ℤ) - (q + 1)) * (Bf.card + q) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3' with h | h <;> omega

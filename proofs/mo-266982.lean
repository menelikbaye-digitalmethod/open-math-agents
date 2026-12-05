import OMAStatements.S_mo_266982

/-!
A nonprincipal ultraproduct of odd prime fields whose characteristics tend to
infinity has characteristic zero and contains a nonsquare. The multiplication table of any
finite-dimensional division algebra over this field specializes to a finite
division ring on a set in the ultrafilter. Wedderburn's little theorem then
gives commutativity, and Artin–Wedderburn gives triviality of the Brauer group.
-/

open Filter Polynomial

namespace OMA.BrauerCounterexample

private noncomputable def prime (n : ℕ) : ℕ :=
  (Nat.exists_infinite_primes (n + 3)).choose

private theorem le_prime (n : ℕ) : n + 3 ≤ prime n :=
  (Nat.exists_infinite_primes (n + 3)).choose_spec.1

private instance (n : ℕ) : Fact (prime n).Prime :=
  ⟨(Nat.exists_infinite_primes (n + 3)).choose_spec.2⟩

private abbrev Residue (n : ℕ) := ZMod (prime n)
private abbrev Sequences := (n : ℕ) → Residue n

private noncomputable def ultrafilter : Ultrafilter ℕ :=
  Ultrafilter.of atTop

private noncomputable def vanishing : Ideal Sequences where
  carrier := {f | ∀ᶠ n in ultrafilter, f n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg] with n hn hm
    simp [Pi.add_apply, hn, hm]
  smul_mem' f g hg := by
    filter_upwards [hg] with n hn
    simp [smul_eq_mul, hn]

private abbrev K := Sequences ⧸ vanishing
private noncomputable abbrev q : Sequences →+* K := Ideal.Quotient.mk vanishing

private theorem q_surjective : Function.Surjective q := Ideal.Quotient.mk_surjective

private theorem q_eq {x y : Sequences} : q x = q y ↔ ∀ᶠ n in ultrafilter, x n = y n := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ n in ultrafilter, x n - y n = 0) ↔ _
  simp only [sub_eq_zero]

private theorem K_one_ne_zero : (1 : K) ≠ 0 := by
  intro h
  have h' : q 1 = q 0 := by simpa using h
  obtain ⟨n, hn⟩ := (q_eq.mp h').exists
  exact one_ne_zero hn

private noncomputable instance : Field K :=
  IsField.toField {
    exists_pair_ne := ⟨1, 0, K_one_ne_zero⟩
    mul_comm := mul_comm
    mul_inv_cancel := by
      intro a ha
      obtain ⟨x, rfl⟩ := q_surjective a
      refine ⟨q (fun n => (x n)⁻¹), ?_⟩
      rw [← map_mul q, ← map_one q, q_eq]
      have h : ∀ᶠ n in ultrafilter, x n ≠ 0 :=
        Ultrafilter.eventually_not.mpr fun hz => ha ((q_eq.mpr hz).trans (map_zero q))
      filter_upwards [h] with n hn
      exact mul_inv_cancel₀ hn }

private instance : CharZero K where
  cast_injective := by
    intro a b hab
    wlog h : a ≤ b generalizing a b
    · exact (this hab.symm (le_of_not_ge h)).symm
    have hzero : ((b - a : ℕ) : K) = 0 := by
      rw [Nat.cast_sub h, hab, sub_self]
    rw [← map_natCast q, ← map_zero q, q_eq] at hzero
    have hlarge : ∀ᶠ n in ultrafilter, b ≤ n :=
      (eventually_ge_atTop b).filter_mono (Ultrafilter.of_le atTop)
    obtain ⟨n, hn, hz⟩ := (hlarge.and hzero).exists
    have hd : prime n ∣ b - a := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hp := le_prime n
    by_contra hne
    have := Nat.le_of_dvd (show 0 < b - a by omega) hd
    omega

private theorem exists_nonsquare_K : ∃ a : K, ¬ IsSquare a := by
  have h (n : ℕ) : ∃ a : Residue n, ¬ IsSquare a := by
    apply FiniteField.exists_nonsquare
    rw [ZMod.ringChar_zmod_n]
    have := le_prime n
    omega
  choose x hx using h
  refine ⟨q x, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := q_surjective y
  rw [← map_mul q, q_eq] at hy
  obtain ⟨n, hn⟩ := hy.exists
  exact hx n ⟨z n, hn⟩

-- The quadratic Kummer extension uses the construction in Jason Starr's MathOverflow comment.
private theorem quadratic_extension_of_nonsquare
    (F : Type) [Field F] [CharZero F] (a : F) (ha : ¬ IsSquare a) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : IsGalois F L),
      (¬ Function.Surjective (algebraMap F L)) ∧
        ∀ σ τ : L ≃ₐ[F] L, σ.trans τ = τ.trans σ := by
  let f : F[X] := X ^ 2 - C a
  have hf : Irreducible f :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ha ⟨b, by simpa [pow_two] using hb.symm⟩
  let : Fact (Irreducible f) := ⟨hf⟩
  let L := AdjoinRoot f
  let : Algebra.IsQuadraticExtension F L := ⟨by
    rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim hf.ne_zero]
    exact natDegree_X_pow_sub_C⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro h
    obtain ⟨b, hb⟩ := h (AdjoinRoot.root f)
    have hroot := AdjoinRoot.eval₂_root f
    change eval₂ (algebraMap F L) (AdjoinRoot.root f) (X ^ 2 - C a) = 0 at hroot
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, ← hb, ← map_pow] at hroot
    exact ha ⟨b, by simpa [pow_two] using ((algebraMap F L).injective hroot).symm⟩
  · intro σ τ
    exact mul_comm' τ σ

section MultiplicationTable

variable {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S]

private noncomputable def tableMul (c : ι → ι → ι → R) :
    (ι → R) →ₗ[R] (ι → R) →ₗ[R] (ι → R) :=
  LinearMap.mk₂ R (fun x y k => ∑ i, ∑ j, x i * y j * c i j k)
    (by intros; ext k; simp [add_mul, Finset.sum_add_distrib])
    (by intros; ext k; simp [mul_assoc, Finset.mul_sum])
    (by intros; ext k; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; ext k; simp [mul_left_comm, mul_assoc, Finset.mul_sum])

private theorem tableMul_apply (c : ι → ι → ι → R) (x y : ι → R) (k : ι) :
    tableMul c x y k = ∑ i, ∑ j, x i * y j * c i j k := rfl

private theorem tableMul_map (f : R →+* S) (c : ι → ι → ι → R) (x y : ι → R) :
    f ∘ tableMul c x y = tableMul (fun i j => f ∘ c i j) (f ∘ x) (f ∘ y) := by
  ext k
  simp [tableMul_apply, map_sum]

private theorem tableMul_basis (c : ι → ι → ι → R) (i j : ι) :
    tableMul c (Pi.basisFun R ι i) (Pi.basisFun R ι j) = c i j := by
  classical
  ext k
  simp [tableMul_apply, Pi.basisFun_apply, Pi.single_apply, Finset.sum_ite_eq']

private theorem basis_map (f : R →+* S) (i : ι) :
    f ∘ Pi.basisFun R ι i = Pi.basisFun S ι i := by
  classical
  ext j
  by_cases h : j = i <;> simp [Pi.basisFun_apply, h]

private def TableLaws (c : ι → ι → ι → R) (e : ι → R) : Prop :=
  (∀ i j k, tableMul c (c i j) (Pi.basisFun R ι k) =
    tableMul c (Pi.basisFun R ι i) (c j k)) ∧
  (∀ i, tableMul c e (Pi.basisFun R ι i) = Pi.basisFun R ι i) ∧
  (∀ i, tableMul c (Pi.basisFun R ι i) e = Pi.basisFun R ι i)

private theorem tableMul_assoc {c : ι → ι → ι → R} {e : ι → R}
    (h : TableLaws c e) (x y z : ι → R) :
    tableMul c (tableMul c x y) z = tableMul c x (tableMul c y z) := by
  let m := tableMul c
  apply LinearMap.congr_fun (f := (m.flip z).comp (m.flip y)) (g := m.flip (m y z)) ?_ x
  apply (Pi.basisFun R ι).ext
  intro i
  let u := Pi.basisFun R ι i
  change m (m u y) z = m u (m y z)
  apply LinearMap.congr_fun (f := (m.flip z).comp (m u)) (g := (m u).comp (m.flip z)) ?_ y
  apply (Pi.basisFun R ι).ext
  intro j
  let v := Pi.basisFun R ι j
  change m (m u v) z = m u (m v z)
  apply LinearMap.congr_fun (f := m (m u v)) (g := (m u).comp (m v)) ?_ z
  apply (Pi.basisFun R ι).ext
  intro k
  simpa only [m, u, v, tableMul_basis, LinearMap.comp_apply] using h.1 i j k

private noncomputable abbrev tableRing (c : ι → ι → ι → R) (e : ι → R) (h : TableLaws c e) :
    Ring (ι → R) where
  __ := Pi.addCommGroup
  mul x y := tableMul c x y
  one := e
  npow n x := Nat.rec e (fun _ z => tableMul c z x) n
  natCast n := Nat.rec 0 (fun _ z => z + e) n
  intCast
    | .ofNat n => Nat.rec 0 (fun _ z => z + e) n
    | .negSucc n => -Nat.rec 0 (fun _ z => z + e) (n + 1)
  mul_assoc := tableMul_assoc h
  one_mul x := LinearMap.congr_fun ((Pi.basisFun R ι).ext h.2.1 : tableMul c e = LinearMap.id) x
  mul_one x := LinearMap.congr_fun ((Pi.basisFun R ι).ext h.2.2 : (tableMul c).flip e = LinearMap.id) x
  zero_mul x := ((tableMul c).flip x).map_zero
  mul_zero x := (tableMul c x).map_zero
  left_distrib x := (tableMul c x).map_add
  right_distrib y z x := ((tableMul c).flip x).map_add y z

end MultiplicationTable

section Transfer

variable {ι : Type} [Fintype ι]

private theorem q_vector_eq {x y : ι → Sequences} :
    q ∘ x = q ∘ y ↔ ∀ᶠ n in ultrafilter, (fun i => x i n) = (fun i => y i n) := by
  simp only [funext_iff, Function.comp_apply, q_eq, eventually_all]

private theorem q_vector_zero {x : ι → Sequences} :
    q ∘ x = 0 ↔ ∀ᶠ n in ultrafilter, (fun i => x i n) = 0 := by
  have hq : q ∘ (0 : ι → Sequences) = (0 : ι → K) := by
    funext i
    exact map_zero q
  rw [← hq, q_vector_eq]
  rfl

private theorem eval_tableMul (n : ℕ) (c : ι → ι → ι → Sequences)
    (x y : ι → Sequences) :
    (fun i => tableMul c x y i n) =
      tableMul (fun i j k => c i j k n) (fun i => x i n) (fun i => y i n) :=
  tableMul_map (Pi.evalRingHom Residue n) c x y

private theorem eval_basis (n : ℕ) (i : ι) :
    (fun j => Pi.basisFun Sequences ι i j n) = Pi.basisFun (Residue n) ι i :=
  basis_map (Pi.evalRingHom Residue n) i

private theorem tableLaws_transfer (c : ι → ι → ι → Sequences) (e : ι → Sequences)
    (h : TableLaws (fun i j => q ∘ c i j) (q ∘ e)) :
    ∀ᶠ n in ultrafilter, TableLaws (fun i j k => c i j k n) (fun i => e i n) := by
  simpa only [TableLaws, ← basis_map q, ← tableMul_map q, q_vector_eq, eval_tableMul,
    eval_basis, eventually_and, eventually_all] using h

-- A choice of zero divisors on a large set would give zero divisors in the ultraproduct.
private theorem tableNoZeroDivisors_transfer (c : ι → ι → ι → Sequences)
    (h : ∀ x y, tableMul (fun i j => q ∘ c i j) x y = 0 → x = 0 ∨ y = 0) :
    ∀ᶠ n in ultrafilter, ∀ x y, tableMul (fun i j k => c i j k n) x y = 0 → x = 0 ∨ y = 0 := by
  classical
  by_contra hn
  have hn := Ultrafilter.eventually_not.mpr hn
  simp only [not_forall, exists_prop, not_or] at hn
  let P (n : ℕ) (x y : ι → Residue n) :=
    tableMul (fun i j k => c i j k n) x y = 0 ∧ x ≠ 0 ∧ y ≠ 0
  have hw (n : ℕ) : ∃ x y, (∃ x' y', P n x' y') → P n x y := by
    by_cases h : ∃ x y, P n x y
    · obtain ⟨x, y, hxy⟩ := h
      exact ⟨x, y, fun _ => hxy⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose x y hxy using hw
  have hxy : ∀ᶠ n in ultrafilter, P n (x n) (y n) := hn.mono hxy
  let X : ι → Sequences := fun i n => x n i
  let Y : ι → Sequences := fun i n => y n i
  have hzero : q ∘ tableMul c X Y = 0 := q_vector_zero.mpr <| by
    simpa only [eval_tableMul] using hxy.mono fun _ h => h.1
  rw [tableMul_map] at hzero
  rcases h (q ∘ X) (q ∘ Y) hzero with hX | hY
  · have := (hxy.and (q_vector_zero.mp hX)).exists
    obtain ⟨n, ha, hb⟩ := this
    exact ha.2.1 hb
  · have := (hxy.and (q_vector_zero.mp hY)).exists
    obtain ⟨n, ha, hb⟩ := this
    exact ha.2.2 hb

private theorem tableComm_of_finite_fields (c : ι → ι → ι → Sequences) (e : ι → Sequences)
    (hlaws : TableLaws (fun i j => q ∘ c i j) (q ∘ e))
    (hunit : q ∘ e ≠ 0)
    (hdom : ∀ x y, tableMul (fun i j => q ∘ c i j) x y = 0 → x = 0 ∨ y = 0)
    (x y : ι → K) :
    tableMul (fun i j => q ∘ c i j) x y = tableMul (fun i j => q ∘ c i j) y x := by
  classical
  choose X hX using fun i => q_surjective (x i)
  choose Y hY using fun i => q_surjective (y i)
  rw [← funext hX, ← funext hY]
  change tableMul (fun i j => q ∘ c i j) (q ∘ X) (q ∘ Y) =
    tableMul (fun i j => q ∘ c i j) (q ∘ Y) (q ∘ X)
  rw [← tableMul_map, ← tableMul_map, q_vector_eq]
  have hl := tableLaws_transfer c e hlaws
  have hd := tableNoZeroDivisors_transfer c hdom
  have he : ∀ᶠ n in ultrafilter, (fun i => e i n) ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun h => hunit (q_vector_zero.mpr h)
  filter_upwards [hl, hd, he] with n hl hd he
  rw [eval_tableMul, eval_tableMul]
  let R := ι → Residue n
  let ring : Ring R := tableRing _ _ hl
  let nontrivial : Nontrivial R := ⟨_, _, he⟩
  let noZeroDivisors := @NoZeroDivisors.mk R ring.toMul ring.toZero
    (fun {a b} h => hd a b h)
  let domain := @NoZeroDivisors.to_isDomain R ring nontrivial noZeroDivisors
  let divisionRing := @Fintype.divisionRingOfIsDomain R ring domain
    (Classical.decEq R) (inferInstanceAs (Fintype (ι → Residue n)))
  exact (@littleWedderburn R divisionRing (inferInstanceAs (Finite (ι → Residue n)))).mul_comm _ _

end Transfer

private theorem division_comm (D : Type) [DivisionRing D] [Algebra K D]
    [Module.Finite K D] (x y : D) : x * y = y * x := by
  classical
  let ι := Fin (Module.finrank K D)
  let b : Module.Basis ι K D := Module.finBasis K D
  let r := b.equivFun
  let c (i j : ι) := r (b i * b j)
  let e := r 1
  have hb (i : ι) : r (b i) = Pi.basisFun K ι i := by
    ext j
    change b.equivFun (b i) j = _
    rw [b.equivFun_self]
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have hb' (i : ι) : r.symm (Pi.basisFun K ι i) = b i := by rw [← hb, r.symm_apply_apply]
  let m : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) :=
    LinearMap.mk₂ K (fun u v => r (r.symm u * r.symm v))
      (by intros; simp [add_mul])
      (by intros; simp)
      (by intros; simp [mul_add])
      (by intros; simp)
  have hm : tableMul c = m := by
    apply (Pi.basisFun K ι).ext
    intro i
    apply (Pi.basisFun K ι).ext
    intro j
    rw [tableMul_basis]
    change c i j = r (r.symm (Pi.basisFun K ι i) * r.symm (Pi.basisFun K ι j))
    rw [hb', hb']
  have hmul (u v : ι → K) : tableMul c u v = r (r.symm u * r.symm v) :=
    congr_arg (fun f : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) => f u v) hm
  have hlaws : TableLaws c e := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j k
      simp only [hmul, c, r.symm_apply_apply, hb', mul_assoc]
    · intro i
      simp [hmul, e]
    · intro i
      simp [hmul, e]
  have hunit : e ≠ 0 := by
    intro h
    exact one_ne_zero (r.injective (h.trans (map_zero r).symm))
  have hdom (u v : ι → K) (h : tableMul c u v = 0) : u = 0 ∨ v = 0 := by
    rw [hmul] at h
    have h' := r.injective (h.trans (map_zero r).symm)
    rcases mul_eq_zero.mp h' with hu | hv
    · exact Or.inl (r.symm.injective (hu.trans (map_zero r.symm).symm))
    · exact Or.inr (r.symm.injective (hv.trans (map_zero r.symm).symm))
  choose C hC using fun i j k => q_surjective (c i j k)
  choose E hE using fun i => q_surjective (e i)
  have hc : (fun i j => q ∘ C i j) = c :=
    funext fun i => funext fun j => funext (hC i j)
  have he : q ∘ E = e := funext hE
  have hcomm := tableComm_of_finite_fields C E
    (by simpa only [hc, he] using hlaws) (by rwa [he]) (by simpa only [hc] using hdom)
    (r x) (r y)
  apply r.injective
  simpa only [hc, hmul, r.symm_apply_apply] using hcomm

private theorem brauer_subsingleton : Subsingleton (BrauerGroup.{0, 0} K) := by
  let B : CSA.{0, 0} K := { toAlgCat := AlgCat.of K K }
  have split (A : CSA.{0, 0} K) : IsBrauerEquivalent A B := by
    let : IsArtinianRing A := IsArtinianRing.of_finite K A
    obtain ⟨n, hn, D, hD, hKD, hfin, ⟨e⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
    let : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) :=
      Algebra.IsCentral.of_algEquiv K A _ e
    have hs (d : D) : ∃ a : K, algebraMap K D a = d := by
      have hm : Matrix.scalar (Fin n) d ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) :=
        Subalgebra.mem_center_iff.mpr fun M =>
          (Matrix.scalar_commute d (division_comm D d) M).symm
      obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff K).mp hm
      refine ⟨a, ?_⟩
      have h := congr_fun (congr_fun ha (0 : Fin n)) (0 : Fin n)
      simpa [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal] using h.symm
    let f : K ≃ₐ[K] D := AlgEquiv.ofBijective (Algebra.ofId K D)
      ⟨(algebraMap K D).injective, hs⟩
    let singleton : Matrix (Fin 1) (Fin 1) A ≃ₐ[K] A :=
      { toFun := fun M => M 0 0
        invFun := fun a _ _ => a
        left_inv := fun M => by
          ext i j
          fin_cases i
          fin_cases j
          rfl
        right_inv := fun _ => rfl
        map_mul' := by intro x y; simp [Matrix.mul_apply]
        map_add' := by intro x y; rfl
        commutes' := by intro a; simp [Matrix.algebraMap_eq_diagonal] }
    exact ⟨1, n, one_ne_zero, hn.out, ⟨singleton.trans (e.trans f.symm.mapMatrix)⟩⟩
  have h (z : BrauerGroup.{0, 0} K) : z = Quotient.mk _ B :=
    Quotient.inductionOn z fun A => Quotient.sound (split A)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end OMA.BrauerCounterexample

open OMA.BrauerCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266982.main) := by
  intro claim
  obtain ⟨a, ha⟩ := exists_nonsquare_K
  obtain ⟨L, _, _, _, hproper, habelian⟩ := quadratic_extension_of_nonsquare K a ha
  exact (not_nontrivial_iff_subsingleton.mpr brauer_subsingleton) (claim K L hproper habelian)


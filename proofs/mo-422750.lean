import OMAStatements.S_mo_422750

open OMA.S_mo_422750

namespace ToricSpectrum

theorem bit_self (v : ZMod 2) : v + v = 0 := by
  revert v
  decide

theorem periodic_const {N : ℕ} [NeZero N] {β : Type*} {f : ZMod N → β}
    (h : ∀ i, f (i + 1) = f i) (i : ZMod N) : f i = f 0 := by
  have H (k : ℕ) : f (k : ZMod N) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.cast_succ, h] using ih
  simpa using H i.val

theorem gradient_zero {N : ℕ} [NeZero N] (a : Bits N) :
    gradient a = 0 ↔ ∀ p, a p = a (0,0) := by
  constructor
  · intro h p
    have H (x y : ZMod 2) (hxy : x + y = 0) : y = x := by
      calc
        y = x + (x + y) := by rw [← add_assoc, bit_self, zero_add]
        _ = x := by rw [hxy, add_zero]
    have h₁ (x y : ZMod N) : a (x+1,y) = a (x,y) :=
      H _ _ (congrFun (congrArg Prod.fst h) (x,y))
    have h₂ (x y : ZMod N) : a (x,y+1) = a (x,y) :=
      H _ _ (congrFun (congrArg Prod.snd h) (x,y))
    exact (periodic_const (f := fun x => a (x,p.2)) (fun x => h₁ x p.2) p.1).trans
      (periodic_const (f := fun y => a (0,y)) (fun y => h₂ 0 y) p.2)
  · intro h
    apply Prod.ext
    · funext p; change a p + a (p.1+1,p.2) = 0
      rw [h p, h (p.1+1,p.2), bit_self]
    · funext p; change a p + a (p.1,p.2+1) = 0
      rw [h p, h (p.1,p.2+1), bit_self]

theorem flux_gradient {N : ℕ} (a : Bits N) : flux (gradient a) = 0 := by
  funext p
  change (a p + a (p.1+1,p.2)) + (a (p.1,p.2+1) + a (p.1+1,p.2+1)) +
    (a p + a (p.1,p.2+1)) + (a (p.1+1,p.2) + a (p.1+1,p.2+1)) = 0
  calc
    _ = (a p + a p) + (a (p.1+1,p.2) + a (p.1+1,p.2)) +
        (a (p.1,p.2+1) + a (p.1,p.2+1)) +
        (a (p.1+1,p.2+1) + a (p.1+1,p.2+1)) := by abel
    _ = _ := by simp [bit_self]

end ToricSpectrum

namespace ToricSpectrum

variable {N : ℕ} [NeZero N]

abbrev Tail (N : ℕ) := {p : Site N // p ≠ 0}
abbrev Patterns (N : ℕ) := Tail N → ZMod 2

def restrictBits (a : Bits N) : Patterns N := fun p => a p.val

def extendBits (a : Patterns N) : Bits N := fun p => if h : p ≠ 0 then a ⟨p,h⟩ else 0

def starMap : Patterns N →ₗ[ZMod 2] Config N where
  toFun a := gradient (extendBits a)
  map_add' a b := by
    have he : extendBits (a+b) = extendBits a + extendBits b := by
      funext p; simp [extendBits]; split <;> simp
    rw [he]; apply Prod.ext <;> funext p <;> dsimp [OMA.S_mo_422750.gradient] <;> abel
  map_smul' c a := by
    have he : extendBits (c • a) = c • extendBits a := by
      funext p; simp [extendBits]
    rw [he]; apply Prod.ext <;> funext p <;> dsimp [OMA.S_mo_422750.gradient] <;> ring

def faceMap : Config N →ₗ[ZMod 2] Patterns N where
  toFun x := restrictBits (flux x)
  map_add' x y := by funext p; dsimp [restrictBits,flux]; abel
  map_smul' c x := by funext p; dsimp [restrictBits,flux]; ring

theorem star_inj : Function.Injective (starMap (N:=N)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro a ha
  have hh := (gradient_zero (extendBits a)).mp (LinearMap.mem_ker.mp ha)
  funext p
  simpa [extendBits, p.property] using hh p.val

theorem face_star (a : Patterns N) : faceMap (starMap a) = 0 := by
  change restrictBits (flux (gradient _)) = 0
  rw [flux_gradient]; rfl

theorem flux_even (x : Config N) : ∑ p, flux x p = 0 := by
  have h₁ : ∑ p : Site N, x.1 (p.1,p.2+1) = ∑ p, x.1 p := by
    have ht (p : Site N) : p + (0,1) = (p.1,p.2+1) := by ext <;> simp
    simpa [ht] using (Equiv.sum_comp (Equiv.addRight ((0,1) : Site N)) x.1)
  have h₂ : ∑ p : Site N, x.2 (p.1+1,p.2) = ∑ p, x.2 p := by
    have ht (p : Site N) : p + (1,0) = (p.1+1,p.2) := by ext <;> simp
    simpa [ht] using (Equiv.sum_comp (Equiv.addRight ((1,0) : Site N)) x.2)
  simp only [flux,Finset.sum_add_distrib,h₁,h₂,bit_self,zero_add]

def delta (p : Site N) : Patterns N := restrictBits (Pi.single p 1)

theorem horiz (p : Site N) :
    faceMap ((Pi.single (p+(0,1)) 1, 0) : Config N) = delta (p+(0,1)) + delta p := by
  classical
  funext q
  dsimp [faceMap,delta,restrictBits,flux]
  simp [Pi.single_apply, Prod.ext_iff]

theorem vert (p : Site N) :
    faceMap ((0, Pi.single (p+(1,0)) 1) : Config N) = delta (p+(1,0)) + delta p := by
  classical
  funext q
  dsimp [faceMap,delta,restrictBits,flux]
  simp [Pi.single_apply, Prod.ext_iff]

theorem face_surj : Function.Surjective (faceMap (N:=N)) := by
  classical
  let R := LinearMap.range (faceMap (N:=N))
  let d (p : Site N) := R.mkQ (delta p)
  have heq (p q : Site N) (hh : delta p + delta q ∈ R) : d p = d q := by
    have h := (Submodule.Quotient.mk_eq_zero R).mpr hh
    change R.mkQ (delta p + delta q) = 0 at h
    rw [map_add] at h
    change d p + d q = 0 at h
    have hq : d q + d q = 0 := by
      change R.mkQ (delta q) + R.mkQ (delta q) = 0
      rw [← map_add]
      have hd : delta q + delta q = 0 := by funext i; exact bit_self _
      rw [hd, map_zero]
    simpa [add_assoc, hq] using congrArg (· + d q) h
  have hh (p : Site N) : d (p+(0,1)) = d p := heq _ _ ⟨_, horiz p⟩
  have hv (p : Site N) : d (p+(1,0)) = d p := heq _ _ ⟨_, vert p⟩
  have hd (p : Site N) : d p = d (0,0) := by
    exact (periodic_const (f:=fun a => d (a,p.2)) (fun a => by simpa using hv (a,p.2)) p.1).trans
      (periodic_const (f:=fun b => d (0,b)) (fun b => by simpa using hh (0,b)) p.2)
  have dz : delta (0 : Site N) = 0 := by
    funext q; simp [delta,restrictBits,Pi.single_apply,q.property]
  have hs (i : Tail N) : Pi.single i (1 : ZMod 2) ∈ R := by
    have hd' := hd i.val
    change R.mkQ (delta i.val) = R.mkQ (delta 0) at hd'
    rw [dz,map_zero] at hd'
    have hmem := (Submodule.Quotient.mk_eq_zero R).mp hd'
    have hdelta : delta i.val = Pi.single i 1 := by
      funext q; simp [delta,restrictBits,Pi.single_apply, Subtype.ext_iff]
    rwa [hdelta] at hmem
  intro a
  change a ∈ R
  have hh' : (∑ i : Tail N, (a i) • Pi.single i (1 : ZMod 2)) ∈ R :=
    R.sum_mem fun i _ => R.smul_mem _ (hs i)
  convert hh' using 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

noncomputable def gauge : Config N →ₗ[ZMod 2] Patterns N := starMap.leftInverse

theorem gauge_star (a : Patterns N) : gauge (starMap a) = a :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr star_inj) a

noncomputable abbrev Hidden (N : ℕ) [NeZero N] := (gauge.prod (faceMap (N:=N))).ker

noncomputable def liftFace (f : Patterns N) : Config N :=
  let x := (face_surj f).choose
  x - starMap (gauge x)

theorem liftFace_spec (f : Patterns N) :
    gauge (liftFace f) = 0 ∧ faceMap (liftFace f) = f := by
  constructor
  · simp [liftFace,gauge_star]
  · simp [liftFace,face_star,(face_surj f).choose_spec]

noncomputable def splitConfig : (Patterns N × Patterns N × Hidden N) ≃ Config N where
  toFun z := starMap z.1 + liftFace z.2.1 + z.2.2.val
  invFun x := (gauge x,faceMap x,⟨x - (starMap (gauge x) + liftFace (faceMap x)),by
    change (gauge _, faceMap _) = 0
    ext1 <;> simp [gauge_star,face_star,(liftFace_spec _).1,(liftFace_spec _).2]⟩)
  left_inv := by
    rintro ⟨a,f,k⟩
    have hg : gauge k.val = 0 := congrArg Prod.fst k.property
    have hf : faceMap k.val = 0 := congrArg Prod.snd k.property
    simp [gauge_star,face_star,(liftFace_spec _).1,(liftFace_spec _).2,hg,hf]
  right_inv := by intro x; dsimp; abel

theorem split_star (z : Patterns N × Patterns N × Hidden N) (a : Patterns N) :
    splitConfig z + starMap a = splitConfig (z.1+a,z.2) := by
  change _ = starMap (_ + _) + _ + _
  rw [map_add]
  change starMap _ + liftFace _ + _ + starMap _ = _
  abel

theorem split_flux (z : Patterns N × Patterns N × Hidden N) :
    faceMap (splitConfig z) = z.2.1 := by
  have hf : faceMap z.2.2.val = 0 := congrArg Prod.snd z.2.2.property
  rw [show splitConfig z = starMap z.1 + liftFace z.2.1 + z.2.2.val from rfl, map_add,map_add,face_star,(liftFace_spec _).2,hf,zero_add,add_zero]

theorem sum_tail (a : EvenBits N) : (∑ i : Tail N, a.val i.val) = a.val 0 := by
  have hh := a.property
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : Site N)] at hh
  simpa [← add_assoc,bit_self] using congrArg (a.val 0 + ·) hh

noncomputable def evenEquiv : EvenBits N ≃ Patterns N where
  toFun a := restrictBits a.val
  invFun u := ⟨fun p => if h : p ≠ 0 then u ⟨p,h⟩ else ∑ i, u i, by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : Site N)]
    simp [fun i : Tail N => i.property, bit_self]⟩
  left_inv a := by
    apply Subtype.ext; funext p
    by_cases h : p = 0
    · subst p; simpa [restrictBits] using sum_tail a
    · simp [h,restrictBits]
  right_inv u := by funext i; simp [restrictBits,i.property]

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

theorem sign_add (a b : ZMod 2) : signBit (a+b) = signBit a * signBit b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> norm_num [signBit,bit_self] <;> decide

theorem sign_inj : Function.Injective signBit := by
  intro a b; rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> norm_num [signBit]

noncomputable def walsh (a : Patterns N) : AddChar (Patterns N) ℂ where
  toFun u := signBit (∑ i, a i * u i)
  map_zero_eq_one' := by simp [signBit]
  map_add_eq_mul' u v := by simp [mul_add,Finset.sum_add_distrib,sign_add]

noncomputable def walshEquiv : Patterns N ≃ AddChar (Patterns N) ℂ := by
  classical
  refine Equiv.ofBijective walsh ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩)
  intro a b h
  funext i
  have hh := DFunLike.congr_fun h (Pi.single i (1 : ZMod 2) : Patterns N)
  apply sign_inj
  simpa [walsh,Pi.single_apply, mul_ite] using hh

def starLabel (v : Site N) : Patterns N := fun i =>
  (if i.val = v then 1 else 0) + (if v = 0 then 1 else 0)

theorem starLabel_spec (v : Site N) : starMap (starLabel v) = gradient (Pi.single v 1) := by
  classical
  have hh (p : Site N) : extendBits (starLabel v) p =
      (Pi.single v 1 : Bits N) p + (if v = 0 then 1 else 0) := by
    by_cases hp : p = 0
    · subst p; by_cases hv : v = 0 <;> simp [hv,extendBits,Pi.single_apply,eq_comm,bit_self]
    · simp [hp,extendBits,starLabel,Pi.single_apply,eq_comm]
  apply Prod.ext <;> funext p <;> change extendBits (starLabel v) _ + extendBits (starLabel v) _ = _
  all_goals rw [hh,hh]; generalize (if v = 0 then (1:ZMod 2) else 0) = c
  all_goals dsimp [OMA.S_mo_422750.gradient]; rw [add_add_add_comm,bit_self,add_zero]

theorem char_star (a : EvenBits N) (v : Site N) :
    walsh (evenEquiv a) (starLabel v) = signBit (a.val v) := by
  classical
  change signBit (∑ i : Tail N, a.val i.val * starLabel v i) = _
  congr 1
  by_cases hv : v = 0
  · subst v; simpa [starLabel, fun i : Tail N => i.property] using sum_tail a
  · let k : Tail N := ⟨v,hv⟩
    have hh (i : Tail N) : (i.val = v) ↔ i = k := @Subtype.ext_iff _ _ i k |>.symm
    simp [starLabel,hv,hh, mul_ite,k]

theorem four_hidden : Nat.card (Hidden N) = 4 := by
  classical
  let k := Fintype.card (Tail N)
  have hc : Fintype.card (Site N) = k+1 := by
    simpa [k] using (Fintype.card_congr (Equiv.optionSubtypeNe (0 : Site N))).symm
  have hh := Fintype.card_congr (splitConfig (N:=N))
  simp only [Fintype.card_prod,Fintype.card_fun,ZMod.card, hc,pow_succ] at hh
  change (2^k) * ((2^k) * Fintype.card (Hidden N)) = _ at hh
  have ht : (2^k * 2^k) * Fintype.card (Hidden N) = (2^k * 2^k) * 4 := by
    calc
      _ = 2^k * (2^k * Fintype.card (Hidden N)) := by ring
      _ = _ := hh
      _ = _ := by ring
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) ht

noncomputable def hiddenEquiv : Hidden N ≃ Fin 4 := by
  classical
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact four_hidden)

noncomputable def wave (j : Patterns N × Patterns N × Hidden N) (x : Config N) : ℂ :=
  if (splitConfig.symm x).2 = j.2 then walsh j.1 (splitConfig.symm x).1 else 0

theorem wave_split (j z : Patterns N × Patterns N × Hidden N) :
    wave j (splitConfig z) = if z.2 = j.2 then walsh j.1 z.1 else 0 := by
  simp [wave]

noncomputable def waveBasis : Module.Basis (Patterns N × Patterns N × Hidden N) ℂ (Config N → ℂ) := by
  classical
  apply basisOfLinearIndependentOfCardEqFinrank (b:=wave)
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have ind : LinearIndependent ℂ (fun a : Patterns N => (walsh a : Patterns N → ℂ)) :=
      (AddChar.linearIndependent _ _).comp walshEquiv walshEquiv.injective
    apply Fintype.linearIndependent_iff.mp ind (fun a => g (a,j.2)) _ j.1
    funext u
    have h := congrFun hg (splitConfig (u,j.2))
    rw [Fintype.sum_prod_type] at h
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wave_split,mul_ite,mul_zero,Pi.zero_apply] at h ⊢
    convert h using 1
    apply Finset.sum_congr rfl
    intro b _
    symm
    rw [Finset.sum_eq_single j.2]
    · simp
    · intro t _ ht; simp [Ne.symm ht]
    · simp
  · rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr splitConfig

theorem waveBasis_apply (j : Patterns N × Patterns N × Hidden N) : waveBasis j = wave j := by
  classical
  simp [waveBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

theorem sum_sign (a : Bits N) : ∑ v, signBit (a v) = (N : ℂ)^2 - 2 * weight a := by
  classical
  have hs (b : ZMod 2) : signBit b = 1 - 2 * (if b = 1 then 1 else 0) := by
    rcases bit_cases b with rfl|rfl <;> norm_num [signBit]
  simp only [hs,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [weight,Site,Fintype.card_prod,
    ZMod.card,pow_two]

end ToricSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_422750.main := by
  classical
  intro N _ _
  let e : (EvenBits N × EvenBits N × Fin 4) ≃
      ToricSpectrum.Patterns N × ToricSpectrum.Patterns N × ToricSpectrum.Hidden N :=
    ToricSpectrum.evenEquiv.prodCongr (ToricSpectrum.evenEquiv.prodCongr ToricSpectrum.hiddenEquiv.symm)
  refine ⟨ToricSpectrum.waveBasis.reindex e.symm, ?_⟩
  intro a f k x
  let j := e (a,f,k)
  change hamiltonian ((ToricSpectrum.waveBasis.reindex e.symm) (a,f,k)) x = _
  rw [Module.Basis.reindex_apply, Equiv.symm_symm,ToricSpectrum.waveBasis_apply]
  change hamiltonian (ToricSpectrum.wave j) x = _ * ToricSpectrum.wave j x
  obtain ⟨z,rfl⟩ := ToricSpectrum.splitConfig.surjective x
  have ha (v : Site N) : ToricSpectrum.wave j (ToricSpectrum.splitConfig z + gradient (Pi.single v 1)) =
      signBit (a.val v) * ToricSpectrum.wave j (ToricSpectrum.splitConfig z) := by
    rw [← ToricSpectrum.starLabel_spec,ToricSpectrum.split_star,ToricSpectrum.wave_split,ToricSpectrum.wave_split]
    change (if z.2 = j.2 then ToricSpectrum.walsh (ToricSpectrum.evenEquiv a) (z.1+_) else 0) = _
    rw [AddChar.map_add_eq_mul,ToricSpectrum.char_star]
    have hj : j.1 = ToricSpectrum.evenEquiv a := rfl
    split <;> simp [mul_comm,hj]
  have hf (v : Site N) : signBit (flux (ToricSpectrum.splitConfig z) v) *
      ToricSpectrum.wave j (ToricSpectrum.splitConfig z) =
      signBit (f.val v) * ToricSpectrum.wave j (ToricSpectrum.splitConfig z) := by
    rw [ToricSpectrum.wave_split]
    by_cases hz : z.2 = j.2
    · have hbits : (⟨flux (ToricSpectrum.splitConfig z), ToricSpectrum.flux_even _⟩ : EvenBits N) = f := by
        apply ToricSpectrum.evenEquiv.injective
        change ToricSpectrum.faceMap (ToricSpectrum.splitConfig z) = j.2.1
        rw [ToricSpectrum.split_flux,hz]
      have hv : flux (ToricSpectrum.splitConfig z) v = f.val v := congrFun (congrArg Subtype.val hbits) v
      rw [hv]
    · simp [hz]
  simp only [hamiltonian, ha,hf,← Finset.sum_mul,ToricSpectrum.sum_sign]
  ring

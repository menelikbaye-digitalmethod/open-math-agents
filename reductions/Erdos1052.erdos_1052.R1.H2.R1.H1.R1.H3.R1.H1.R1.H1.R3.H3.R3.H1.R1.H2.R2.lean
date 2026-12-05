import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1

/-! For every interval of a normalized prime ray above 17, the number of
8-steps is at most six times one plus the number of letters outside {2,8}.
For 14-steps the analogous constant is 49. In particular, when the possible
multipliers are 2, 8 and 14, the counts of 8 and 14 bound each other on
every interval. This refines the {2,8} eventual obstruction in desk note
#302573; the modular marker and factor-complexity argument strengthens the
aperiodicity in PR #56734. The companion-ray reduction in PR #69124 and
the shifted-power exclusions in PR #89367 address different restrictions. -/

namespace BoundedRay

/-! Modulo 455 the only cycles using 14 have words (2,14,14) and
(14,14,2,14,14), up to rotation. Primality modulo 17 and 11 bounds
respectively the runs around those cycles. The weighted graph has potential
at most 49. Modulo 35 the analogous potential for 8 is at most 6. -/

/- A bounded potential charges every occurrence of 14 in a block over
`{2,14}`. The kernel checks every row of the residue certificate. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2000 in
theorem weight_14 : ∃ w : ℕ → ℕ, (∀x,w x ≤ 49) ∧
    ∀ x y a : ℕ, x.Coprime 455 → y.Coprime 455 → x.Coprime 187 → y.Coprime 187 →
      y+1=a*x → a=2 ∨ a=14 → w y + (if a=14 then 1 else 0) ≤ w x := by
  let offsetTable : Array ℕ := #[0,0,3,3,0,0,38,0,35,39,0,38,49,0,0,0,36,39,35,48,0,0,46,37,45,0,0,0,0,41,0,36,
    42,39,1,0,42,48,41,0,0,2,0,22,46,0,34,45,41,0,0,44,0,0,35,0,0,41,37,0,0,36,47,0,
    47,0,0,1,3,44,0,40,44,35,0,0,40,0,0,0,0,2,39,35,0,0,40,46,37,45,0,0,0,1,41,0,
    36,43,0,3,0,42,48,41,0,0,36,35,22,0,0,23,0,41,43,0,44,0,0,0,0,34,41,37,0,0,0,47,
    43,47,0,0,3,0,44,0,40,44,35,36,0,40,49,0,0,0,2,0,35,48,0,40,46,37,0,0,0,0,1,41,
    0,0,43,39,3,0,42,48,0,0,0,36,4,22,46,0,34,45,41,0,0,44,0,0,35,0,4,41,23,0,0,36,
    47,43,47,0,0,3,3,44,0,40,44,0,39,0,40,49,0,0,0,36,39,35,0,0,40,0,37,45,0,0,0,1,
    0,0,36,43,39,3,0,0,48,41,0,0,36,35,0,46,0,34,45,41,42,0,44,0,0,0,0,34,0,37,0,0,
    23,47,43,0,0,0,3,3,44,0,0,44,35,39,0,40,49,0,0,0,36,36,35,48,0,40,46,37,0,0,0,0,
    1,41,0,2,43,39,0,0,42,48,41,0,0,0,35,22,46,0,34,45,0,43,0,44,0,0,4,0,34,41,37,0,
    0,36,0,43,47,0,0,3,3,0,0,40,44,35,39,0,0,49,0,0,0,36,39,0,48,0,40,46,37,45,0,0,
    0,1,0,0,23,0,39,3,0,42,48,41,0,0,36,35,22,46,0,0,45,41,43,0,44,0,0,35,0,34,40,37,
    0,0,36,47,43,0,0,0,0,3,44,0,36,44,23,0,0,40,49,0,0,0,0,39,35,48,0,40,46,0,45,0,
    0,0,1,40,0,36,43,39,0,0,42,0,41,0,0,1,35,2,0,0,34,45,41,43,0,0,0,0,35,0,34,41,
    0,0,0,36,47,43,47]
  let low (r : Fin 455) := offsetTable[r.val]?.getD 0
  let q (r : Fin 455) :=
    if r.val = 146 then 17 else
    if r.val = 291 then 17 else
    if r.val = 433 then 17 else
    if r.val = 111 then 11 else
    if r.val = 188 then 11 else
    if r.val = 256 then 11 else
    if r.val = 356 then 11 else
    if r.val = 398 then 11 else
    1
  let cap (r : Fin 455) :=
    if r.val = 146 then 19 else
    if r.val = 291 then 19 else
    if r.val = 433 then 20 else
    if r.val = 111 then 11 else
    if r.val = 188 then 10 else
    if r.val = 256 then 13 else
    if r.val = 356 then 13 else
    if r.val = 398 then 12 else
    0
  let b (r : Fin 455) (v : ℕ) :=
    if r.val = 146 then (#[0,9,19,4,5,15,0,1,11,0,6,7,17,2,3,13,2] : Array ℕ)[v]?.getD 0 else
    if r.val = 291 then (#[0,9,6,19,7,4,17,5,2,15,3,0,13,1,2,11,8] : Array ℕ)[v]?.getD 0 else
    if r.val = 433 then (#[0,3,7,2,6,10,14,18,1,1,5,0,4,8,12,16,20] : Array ℕ)[v]?.getD 0 else
    if r.val = 111 then (#[0,3,11,6,0,2,2,4,7,1,6] : Array ℕ)[v]?.getD 0 else
    if r.val = 188 then (#[0,6,2,1,0,10,1,5,5,3,9] : Array ℕ)[v]?.getD 0 else
    if r.val = 256 then (#[0,4,8,5,0,9,4,2,13,1,3] : Array ℕ)[v]?.getD 0 else
    if r.val = 356 then (#[0,4,5,9,2,1,0,8,0,4,13] : Array ℕ)[v]?.getD 0 else
    if r.val = 398 then (#[0,12,3,8,0,7,3,2,4,1,5] : Array ℕ)[v]?.getD 0 else
    0
  let next (r : Fin 455) (a : ℕ) : Fin 455 :=
    ⟨(a*r.val+454)%455, Nat.mod_lt _ (by decide)⟩
  let valid (r : Fin 455) (a : ℕ) : Prop :=
    let t := next r a
    let cost := if a=14 then 1 else 0
    t.val.Coprime 455 →
      low t + cap t + cost ≤ low r ∨
      (q r=q t ∧ ∀ v : Fin 17, v.val < q r → (q r=1 ∨ v.val≠0) →
        (q r=1 ∨ (a*v.val+(q r-1))%q r≠0) →
        low t + b t ((a*v.val+(q r-1))%q r) + cost ≤ low r + b r v.val)
  have certificate : ∀ r : Fin 455,
      (q r=1 ∨ q r=11 ∨ q r=17) ∧ low r + cap r ≤ 49 ∧
      (∀ v : Fin 17, v.val < q r → b r v.val ≤ cap r) ∧
      (r.val.Coprime 455 → valid r 2 ∧ valid r 14) := by
    dsimp only [valid]
    decide +kernel
  let res (x : ℕ) : Fin 455 := ⟨x%455,Nat.mod_lt _ (by decide)⟩
  let w (x : ℕ) := low (res x) + b (res x) (x%q (res x))
  have qrange (x : ℕ) : 0 < q (res x) ∧ q (res x) ≤ 17 := by
    rcases (certificate (res x)).1 with h|h|h <;> omega
  have remrange (x : ℕ) := Nat.mod_lt x (qrange x).1
  have bonus (x : ℕ) : b (res x) (x%q (res x)) ≤ cap (res x) := by
    have h := remrange x
    exact (certificate (res x)).2.2.1 ⟨_, lt_of_lt_of_le h (qrange x).2⟩ h
  refine ⟨w, fun x => (Nat.add_le_add_left (bonus x) _).trans (certificate (res x)).2.1, ?_⟩
  intro x y a hx hy hx' hy' e letter
  have step : next (res x) a = res y := by
    apply Fin.ext
    rcases letter with rfl|rfl <;> dsimp only [next,res] <;> omega
  have cp (z : ℕ) (hz : z.Coprime 455) : (res z).val.Coprime 455 := by
    change (z%455).gcd 455=1
    rwa [← Nat.gcd_rec, Nat.gcd_comm]
  have checks := (certificate (res x)).2.2.2 (cp x hx)
  have h : valid (res x) a := letter.elim (fun eq => eq ▸ checks.1) (fun eq => eq ▸ checks.2)
  dsimp only [valid] at h
  rw [step] at h
  rcases h (cp y hy) with strict | ⟨same, transport⟩
  · exact (Nat.add_le_add_right (Nat.add_le_add_left (bonus y) _) _).trans
      (strict.trans (Nat.le_add_right ..))
  · have nextval : y%q (res x) = (a*(x%q (res x))+(q (res x)-1))%q (res x) := by
      rcases (certificate (res x)).1 with h|h|h <;> rw [h] <;>
        rcases letter with rfl|rfl <;> omega
    have allowed (z : ℕ) (hz : z.Coprime 187) : q (res x)=1 ∨ z%q (res x)≠0 := by
      rcases (certificate (res x)).1 with h|h|h
      · exact Or.inl h
      all_goals
        right
        rw [h]
        intro bad
        have d := Nat.dvd_of_mod_eq_zero bad
        have common := Nat.dvd_gcd d (by decide : _ ∣ 187)
        rw [hz] at common
        norm_num at common
    have h := transport ⟨x%q (res x),lt_of_lt_of_le (remrange x) (qrange x).2⟩
      (remrange x) (allowed x hx') (by simpa only [←nextval] using allowed y hy')
    dsimp only [w]
    rw [←nextval] at h
    simpa only [←same] using h


/- A bounded potential charges every occurrence of 8 in a block over
`{2,8}`. The kernel checks every row of the residue certificate. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2000 in
theorem weight_8 : ∃ w : ℕ → ℕ, (∀x,w x ≤ 6) ∧
    ∀ x y a : ℕ, x.Coprime 35 → y.Coprime 35 → x.Coprime 187 → y.Coprime 187 →
      y+1=a*x → a=2 ∨ a=8 → w y + (if a=8 then 1 else 0) ≤ w x := by
  let offsetTable : Array ℕ := #[0,0,2,2,4,0,5,0,0,4,0,5,1,5,0,0,3,4,3,6,0,0,0,1,4,0,3,3,0,0,0,3,
    0,4,4]
  let low (r : Fin 35) := offsetTable[r.val]?.getD 0
  let q (r : Fin 35) :=
    1
  let cap (r : Fin 35) :=
    0
  let b (r : Fin 35) (v : ℕ) :=
    0
  let next (r : Fin 35) (a : ℕ) : Fin 35 :=
    ⟨(a*r.val+34)%35, Nat.mod_lt _ (by decide)⟩
  let valid (r : Fin 35) (a : ℕ) : Prop :=
    let t := next r a
    let cost := if a=8 then 1 else 0
    t.val.Coprime 35 →
      low t + cap t + cost ≤ low r ∨
      (q r=q t ∧ ∀ v : Fin 17, v.val < q r → (q r=1 ∨ v.val≠0) →
        (q r=1 ∨ (a*v.val+(q r-1))%q r≠0) →
        low t + b t ((a*v.val+(q r-1))%q r) + cost ≤ low r + b r v.val)
  have certificate : ∀ r : Fin 35,
      (q r=1 ∨ q r=11 ∨ q r=17) ∧ low r + cap r ≤ 6 ∧
      (∀ v : Fin 17, v.val < q r → b r v.val ≤ cap r) ∧
      (r.val.Coprime 35 → valid r 2 ∧ valid r 8) := by
    dsimp only [valid]
    decide +kernel
  let res (x : ℕ) : Fin 35 := ⟨x%35,Nat.mod_lt _ (by decide)⟩
  let w (x : ℕ) := low (res x) + b (res x) (x%q (res x))
  have qrange (x : ℕ) : 0 < q (res x) ∧ q (res x) ≤ 17 := by
    rcases (certificate (res x)).1 with h|h|h <;> omega
  have remrange (x : ℕ) := Nat.mod_lt x (qrange x).1
  have bonus (x : ℕ) : b (res x) (x%q (res x)) ≤ cap (res x) := by
    have h := remrange x
    exact (certificate (res x)).2.2.1 ⟨_, lt_of_lt_of_le h (qrange x).2⟩ h
  refine ⟨w, fun x => (Nat.add_le_add_left (bonus x) _).trans (certificate (res x)).2.1, ?_⟩
  intro x y a hx hy hx' hy' e letter
  have step : next (res x) a = res y := by
    apply Fin.ext
    rcases letter with rfl|rfl <;> dsimp only [next,res] <;> omega
  have cp (z : ℕ) (hz : z.Coprime 35) : (res z).val.Coprime 35 := by
    change (z%35).gcd 35=1
    rwa [← Nat.gcd_rec, Nat.gcd_comm]
  have checks := (certificate (res x)).2.2.2 (cp x hx)
  have h : valid (res x) a := letter.elim (fun eq => eq ▸ checks.1) (fun eq => eq ▸ checks.2)
  dsimp only [valid] at h
  rw [step] at h
  rcases h (cp y hy) with strict | ⟨same, transport⟩
  · exact (Nat.add_le_add_right (Nat.add_le_add_left (bonus y) _) _).trans
      (strict.trans (Nat.le_add_right ..))
  · have nextval : y%q (res x) = (a*(x%q (res x))+(q (res x)-1))%q (res x) := by
      rcases (certificate (res x)).1 with h|h|h <;> rw [h] <;>
        rcases letter with rfl|rfl <;> omega
    have allowed (z : ℕ) (hz : z.Coprime 187) : q (res x)=1 ∨ z%q (res x)≠0 := by
      rcases (certificate (res x)).1 with h|h|h
      · exact Or.inl h
      all_goals
        right
        rw [h]
        intro bad
        have d := Nat.dvd_of_mod_eq_zero bad
        have common := Nat.dvd_gcd d (by decide : _ ∣ 187)
        rw [hz] at common
        norm_num at common
    have h := transport ⟨x%q (res x),lt_of_lt_of_le (remrange x) (qrange x).2⟩
      (remrange x) (allowed x hx') (by simpa only [←nextval] using allowed y hy')
    dsimp only [w]
    rw [←nextval] at h
    simpa only [←same] using h

end BoundedRay

namespace BoundedRay

/-- On an interval each distinguished letter consumes one unit of potential.
An interruption can replenish the potential by at most its full range. -/
theorem charge_interval (m w : ℕ → ℕ) (d C : ℕ) (cap : ∀j,w j ≤ C)
    (step : ∀ j, m j=2 ∨ m j=d → w (j+1) + (if m j=d then 1 else 0) ≤ w j) (k : ℕ) :
    (∑ i ∈ Finset.range k, if m i=d then 1 else 0) ≤
      C*(1+∑ i ∈ Finset.range k, if m i=2 ∨ m i=d then 0 else 1) := by
  have bound (k : ℕ) :
      w k + (∑ i ∈ Finset.range k, if m i=d then 1 else 0) ≤
      w 0 + C*(∑ i ∈ Finset.range k, if m i=2 ∨ m i=d then 0 else 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_add]
      by_cases h : m k=2 ∨ m k=d
      · have := step k h
        simp only [if_pos h, Nat.mul_zero, Nat.add_zero] at *
        omega
      · have hd : m k≠d := fun x => h (Or.inr x)
        simp only [if_neg h, if_neg hd, Nat.mul_one, Nat.add_zero] at *
        have := cap (k+1)
        omega
  have := bound k
  have := cap 0
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem normalized_charge (u v : ℕ → ℕ) (mono : StrictMono u)
    (pr : ∀ j, (3*u j+1).Prime) (step : ∀ j, u (j+1)=(6*v j+2)*u j+2*v j)
    (d C M : ℕ) (divisors : ∀ p ∈ M.primeFactors,p ≤ 17) (pos : M ≠ 0)
    (certificate : ∃ w : ℕ → ℕ, (∀x,w x ≤ C) ∧ ∀ x y a : ℕ,
      x.Coprime M → y.Coprime M → y+1=a*x → a=2 ∨ a=6*d+2 →
      w y + (if a=6*d+2 then 1 else 0) ≤ w x)
    (s k : ℕ) (high : 17 < 3*u s+1) :
    (∑ i ∈ Finset.range k, if v (s+i)=d then 1 else 0) ≤
      C*(1+∑ i ∈ Finset.range k, if v (s+i)=0 ∨ v (s+i)=d then 0 else 1) := by
  obtain ⟨w,cap,drop⟩ := certificate
  let f (j : ℕ) := 3*u (s+j)+1
  let m (j : ℕ) := 6*v (s+j)+2
  have edge (j : ℕ) : f (j+1)+1=m j*f j := by
    dsimp [f,m]
    rw [←Nat.add_assoc, step]
    ring
  have cp (j : ℕ) : (f j).Coprime M := by
    apply (pr (s+j)).coprime_iff_not_dvd.mpr
    intro divides
    have bound := divisors (f j) (Nat.mem_primeFactors.mpr ⟨pr _, divides, pos⟩)
    have le := mono.monotone (show s ≤ s+j by omega)
    dsimp [f] at bound
    omega
  have h := charge_interval m (fun j => w (f j)) (6*d+2) C (fun j => cap _) (fun j h =>
    drop _ _ _ (cp j) (cp (j+1)) (edge j) h) k
  have eqd (i : ℕ) : m i=6*d+2 ↔ v (s+i)=d := by dsimp [m]; omega
  have eqz (i : ℕ) : m i=2 ↔ v (s+i)=0 := by dsimp [m]; omega
  simpa only [eqd,eqz] using h

end BoundedRay

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H2_R2

/-- Finite prefix markers modulo supplier primes and unbounded excess
of factor complexity over block length. -/
def H1 : Prop := ∀ (u v : ℕ → ℕ) (V : ℕ),
    (∀ j, (3*u j+1).Prime) → (∀ j, u (j+1)=(6*v j+2)*u j+2*v j) →
    (∀ j, v j ≤ V) → (∀ i j, (3*u i+1)∣(3*u (j+1)+1)+1 → i=j) →
    (∀ s, ∃ L, ∀ t > 0, ∃ h < L,
      ((6*v (s+1+h)+2 : ℕ) : ZMod (3*u s+1)) ≠ ((6*v (s+1+t+h)+2 : ℕ) : ZMod (3*u s+1))) ∧
    (∀ C, ∃ N, ∀ n ≥ N, n+C < (Set.range (fun j (i : Fin n) => Fin.ofNat (V+1) (v (j+i)))).ncard)

/-- Exclude embeddings whose multiplier word obeys the symbolic and
quantitative restrictions simultaneously. -/
def H2 : Prop :=
  ∀ (q B W : ℕ) (u v : ℕ → ℕ) (V : ℕ), StrictMono u →
    (∀ j, (3*u j+1).Prime) →
    (∀ j, u (j+1) = (6*v j+2)*u j+2*v j) →
    (∀ j, v j ≤ V) → (∀ N : ℕ, ∃ j ≥ N, 0 < v j) →
    (∀ i j, (3*u i+1) ∣ (3*u (j+1)+1)+1 → i=j) →
    (∀ s, ∃ L, ∀ t > 0, ∃ h < L,
      ((6*v (s+1+h)+2 : ℕ) : ZMod (3*u s+1)) ≠ ((6*v (s+1+t+h)+2 : ℕ) : ZMod (3*u s+1))) →
    (∀ C, ∃ N, ∀ n ≥ N, n+C < (Set.range (fun j (i : Fin n) => Fin.ofNat (V+1) (v (j+i)))).ncard) →
    (∀ s k, 17 < 3*u s+1 → ∀ d ∈ ({1,2} : Finset ℕ),
      (∑ i ∈ Finset.range k, if v (s+i)=d then 1 else 0) ≤
        (if d=1 then 6 else 49)*(1+∑ i ∈ Finset.range k, if v (s+i)=0 ∨ v (s+i)=d then 0 else 1)) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
      A < n.factorization 2 → ∃ j ≤ k, 3*u j+1 ∉ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1.H2 := by
  intro symbolics residual q B W u v V mono pr step cap often supplier
  obtain ⟨mark,growth⟩ := symbolics u v V pr step cap supplier
  apply residual q B W u v V mono pr step cap often supplier mark growth
  intro s k large d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl|rfl
  · change _ ≤ 6*_
    apply BoundedRay.normalized_charge u v mono pr step 1 6 6545 _ (by decide) _ s k large
    · intro p hp
      rw [show (6545:ℕ).primeFactors = ({5,7,11,17} : Finset ℕ) by decide +kernel] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      omega
    · obtain ⟨w,cap,drop⟩ := BoundedRay.weight_8
      refine ⟨w, cap, fun x y a hx hy e letters => ?_⟩
      have xx := Nat.coprime_mul_iff_right.mp (show x.Coprime (35*187) from hx)
      have yy := Nat.coprime_mul_iff_right.mp (show y.Coprime (35*187) from hy)
      exact drop x y a xx.1 yy.1 xx.2 yy.2 e letters
  · change _ ≤ 49*_
    apply BoundedRay.normalized_charge u v mono pr step 2 49 85085 _ (by decide) _ s k large
    · intro p hp
      rw [show (85085:ℕ).primeFactors = ({5,7,11,13,17} : Finset ℕ) by decide +kernel] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      omega
    · obtain ⟨w,cap,drop⟩ := BoundedRay.weight_14
      refine ⟨w, cap, fun x y a hx hy e letters => ?_⟩
      have xx := Nat.coprime_mul_iff_right.mp (show x.Coprime (455*187) from hx)
      have yy := Nat.coprime_mul_iff_right.mp (show y.Coprime (455*187) from hy)
      exact drop x y a xx.1 yy.1 xx.2 yy.2 e letters

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H2_R2

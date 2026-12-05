import OMAReductions.R_oeis_a092938_R1

/-!
# Small endpoints and short central gaps for prime midpoints

The finite hypothesis also includes composite midpoints. The remaining search
has endpoints outside both fixed boundary windows. CRT and Dirichlet give
infinitely many midpoints where both windows fail simultaneously. The earlier reduction by
@betaww gives the same-residue formulation for the nontrivial prime pair.
-/

-- Credit: @csjune

namespace OMA.R_oeis_a092938_R1_H1_R2

/-- The sharp bound for the least left endpoint in this finite window is 601. -/
def H1 : Prop := ∀ q : ℕ, 7 ≤ q → q ≤ 1000000 → q % 6 = 1 →
  ∃ p : ℕ, p.Prime ∧ p < q ∧ (2*q-p).Prime ∧ p ≤ 601 ∧ (q ≠ 538711 → p < 601)

/-- Both the fixed lower-endpoint search and the fixed central-distance search have failed. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 1000000 < q → q % 6 = 1 →
  (∀ p : ℕ, p.Prime → p ≤ 601 → ¬(2*q-p).Prime) →
  (∀ d : ℕ, 0 < d → d ≤ 601 → ¬((q-d).Prime ∧ (q+d).Prime)) →
  ∃ p : ℕ, 601 < p ∧ p+601 < q ∧ p.Prime ∧ (2*q-p).Prime

private theorem affine_residue {c m u v : ℕ} (hc : c.Coprime m) (hu : u ≤ m) :
    ∃ a : ℕ, c*a+u ≡ v [MOD m] := by
  let b := Nat.chineseRemainder hc 0 (m+v-u)
  obtain ⟨a,ha⟩ := Nat.modEq_zero_iff_dvd.mp b.property.1
  have rel := b.property.2.add_right u
  rw [Nat.sub_add_cancel (by omega : u ≤ m+v),ha] at rel
  exact ⟨a,rel.trans (by simp)⟩

/-- One prime progression simultaneously supplies large square factors for any finite
family of affine shifts with nonzero offsets. Distinct forms get distinct sieving primes. -/
theorem avoid_affine_forms (T K B : ℕ) (c u v : Fin T → ℕ)
    (forms : ∀ i, 0 < c i ∧ c i ≤ K ∧ u i ≤ K ∧ v i ≤ K ∧ u i ≠ v i) :
    ∃ q > B+K, q.Prime ∧ q % 6 = 1 ∧ ∀ i, ∃ l > K, l.Prime ∧ l^2 ∣ c i*q+u i-v i := by
  classical
  let l (i : Fin T) := Nat.nth Nat.Prime (K+i.val+7)
  let m (i : Fin T) := l i ^ 2
  have prime (i : Fin T) : (l i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have large (i : Fin T) : K+i.val+7 ≤ l i := Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  have pairwise (i j : Fin T) (ne : i ≠ j) : (m i).Coprime (m j) := by
    have hcop : (l i).Coprime (l j) := by
      apply (Nat.coprime_primes (prime i) (prime j)).mpr
      intro h
      have he : K+i.val+7 = K+j.val+7 := Nat.nth_injective Nat.infinite_setOfPred_prime h
      exact ne (Fin.ext (by omega))
    exact hcop.pow 2 2
  have residues (i : Fin T) : ∃ a : ℕ, c i*a+u i ≡ v i [MOD m i] := by
    obtain ⟨hc,hcK,hu,_,_⟩ := forms i
    have hcop : (c i).Coprime (l i) := ((prime i).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hc (by have := large i; omega))).symm
    apply affine_residue (hcop.pow_right 2)
    exact (show u i ≤ l i by have := large i; omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  choose a ha using residues
  let D := ∏ i : Fin T, m i
  let crt := Nat.chineseRemainderOfFinset a m Finset.univ
    (fun i _ => pow_ne_zero _ (prime i).ne_zero) (fun i _ j _ ne => pairwise i j ne)
  have six : Nat.Coprime 6 D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    have hc : Nat.Coprime 6 (l i) := ((prime i).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) (by have := large i; omega))).symm
    exact hc.pow_right 2
  let b := Nat.chineseRemainder six 1 crt.val
  have divides (i : Fin T) : m i ∣ D := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have shifted (i : Fin T) : c i*b.val+u i ≡ v i [MOD m i] := by
    have h : b.val ≡ a i [MOD m i] := (Nat.ModEq.of_dvd (divides i) b.property.2).trans
      (crt.property i (Finset.mem_univ i))
    exact ((h.mul_left (c i)).add_right (u i)).trans (ha i)
  have primitive : b.val.Coprime (6*D) := by
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · change b.val.gcd 6 = 1
      rw [b.property.1.gcd_eq]
      decide
    · apply Nat.coprime_prod_right_iff.mpr
      intro i _
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply (prime i).coprime_iff_not_dvd.mpr
      intro hb
      have hzero := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hb (c i))).add_right (u i)
      have hgone : c i*b.val+u i ≡ u i [MOD l i] := by simpa using hzero
      have uv := hgone.symm.trans (Nat.ModEq.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)) (shifted i))
      change u i % l i = v i % l i at uv
      obtain ⟨_,_,hu,hv,hne⟩ := forms i
      have hbig := large i
      rw [Nat.mod_eq_of_lt (by omega : u i < l i),Nat.mod_eq_of_lt (by omega : v i < l i)] at uv
      exact hne uv
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (prime i).ne_zero)
  obtain ⟨q,hq,primeq,hrel⟩ := Nat.forall_exists_prime_gt_and_modEq (B+K) (mul_ne_zero (by decide) hD) primitive
  refine ⟨q,hq,primeq,(Nat.ModEq.of_dvd (dvd_mul_right 6 D) hrel).trans b.property.1,?_⟩
  intro i
  have h := Nat.ModEq.of_dvd ((divides i).trans (dvd_mul_left D 6)) hrel
  have hh := ((h.mul_left (c i)).add_right (u i)).trans (shifted i)
  exact ⟨l i,by have := large i; omega,prime i,hh.symm.dvd'⟩

/-- Every fixed width occurs simultaneously on both sides of prime midpoints and
immediately to the left of their doubles. The excluded neighbors are not squarefree. -/
theorem simultaneous_windows (W B : ℕ) : ∃ q > B+W, q.Prime ∧ q % 6 = 1 ∧
    ∀ j : ℕ, 0 < j → j ≤ W → ¬Squarefree (q-j) ∧ ¬Squarefree (q+j) ∧ ¬Squarefree (2*q-j) := by
  let c := fun i : Fin (3*W) => if i.val < 2*W then 1 else 2
  let u := fun i : Fin (3*W) => if i.val < W then i.val+1 else 0
  let v := fun i : Fin (3*W) => if i.val < W then 0 else if i.val < 2*W then i.val-W+1 else i.val-2*W+1
  have bounds (i : Fin (3*W)) : 0 < c i ∧ c i ≤ W+2 ∧ u i ≤ W+2 ∧ v i ≤ W+2 ∧ u i ≠ v i := by
    have h := i.isLt
    dsimp [c,u,v]
    split_ifs <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> first | trivial | omega
  obtain ⟨q,hq,hprime,hmod,factors⟩ := avoid_affine_forms (3*W) (W+2) B c u v bounds
  refine ⟨q,by omega,hprime,hmod,?_⟩
  intro j hp hj
  have fails (i : Fin (3*W)) : ¬Squarefree (c i*q+u i-v i) := by
    obtain ⟨l,_,pl,hl⟩ := factors i
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp h l pl (by simpa [sq] using hl)
  have up := fails ⟨j-1,by omega⟩
  have down := fails ⟨W+j-1,by omega⟩
  have twice := fails ⟨2*W+j-1,by omega⟩
  have h0 : j-1 < W := by omega
  have h1 : j-1 < 2*W := by omega
  have h2 : ¬W+j-1 < W := by omega
  have h3 : W+j-1 < 2*W := by omega
  have h4 : ¬2*W+j-1 < W := by omega
  have h5 : ¬2*W+j-1 < 2*W := by omega
  have x0 : j-1+1=j := by omega
  have x1 : W+j-1-W+1=j := by omega
  have x2 : 2*W+j-1-2*W+1=j := by omega
  simpa [c,u,v,h0,h1,h2,h3,h4,h5,x0,x1,x2] using And.intro down (And.intro up twice)

/-- Neither a fixed endpoint cutoff nor a fixed set of central distances is sufficient,
even when the two searches are combined. -/
theorem hard_inputs (W B : ℕ) : ∃ q > B+W, q.Prime ∧ q % 6 = 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ W → ¬(2*q-p).Prime) ∧
    (∀ d : ℕ, 0 < d → d ≤ W → ¬((q-d).Prime ∧ (q+d).Prime)) := by
  obtain ⟨q,hq,hp,hm,windows⟩ := simultaneous_windows W B
  exact ⟨q,hq,hp,hm,fun p pp pw h => (windows p pp.pos pw).2.2 h.squarefree,
    fun d hd dw h => (windows d hd dw).1 h.1.squarefree⟩

/-- Arbitrarily many central pairs can pass every trial divisor through `K` on both
sides even though both entries have a square factor. The offsets are multiples of `K!`. -/
theorem rough_composite_pairs (K W B : ℕ) : ∃ q > B, q.Prime ∧ q % 6 = 1 ∧
    ∀ t : ℕ, 0 < t → t ≤ W → let d := t*K.factorial
      (q-d).Coprime K.factorial ∧ (q+d).Coprime K.factorial ∧
      ¬Squarefree (q-d) ∧ ¬Squarefree (q+d) := by
  let M := K.factorial
  obtain ⟨q,hq,hp,hm,windows⟩ := simultaneous_windows (W*M) (B+K)
  refine ⟨q,by omega,hp,hm,?_⟩
  intro t ht hw
  let d := t*M
  have hpos : 0 < d := Nat.mul_pos ht (Nat.factorial_pos _)
  have hlim : d ≤ W*M := Nat.mul_le_mul_right M hw
  have hqd : d ≤ q := by omega
  have hcop : q.Coprime M := hp.coprime_factorial_of_lt (by omega)
  have hd : d ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M t)
  have plus : q+d ≡ q [MOD M] := by simpa using hd.add_left q
  have minus : q-d ≡ q [MOD M] := by simpa [Nat.sub_add_cancel hqd] using (hd.add_left (q-d)).symm
  have bad := windows d hpos hlim
  exact ⟨minus.gcd_eq.trans hcop, plus.gcd_eq.trans hcop, bad.1, bad.2.1⟩

/-- A prime progression centered at q whose step and least prime exceed W. -/
theorem centered_progression {W k a s : ℕ} (ha : W < a) (hs : W < s)
    (primes : ∀ t ≤ 2*k, (a+t*s).Prime) :
    ∃ d > W, W+k*d < a+k*s ∧
      ∀ i ≤ k, (a+k*s-i*d).Prime ∧ (a+k*s+i*d).Prime := by
  refine ⟨s,hs,by omega,fun i hi => ?_⟩
  have hl := primes (k-i) (by omega)
  have hr := primes (k+i) (by omega)
  have order := Nat.mul_le_mul_right s hi
  rw [Nat.sub_mul] at hl
  rw [Nat.add_mul] at hr
  exact ⟨by rwa [show a+k*s-i*s = a+(k*s-i*s) by omega],
    by rwa [Nat.add_assoc]⟩

/-- The exceptional primes admit no progression of this length above W.
Theorem 1.2 of Green and Tao, Annals of Mathematics 167 (2008), then
gives the exception set relative upper density zero in the primes. -/
theorem exceptional_progression_impossible {W k a e : ℕ} (ha : W < a) (he : 0 < e)
    (terms : ∀ t ≤ 2*(k*(W+1)),
      (a+t*e).Prime ∧ ¬∃ d > W, W+k*d < a+t*e ∧
        ∀ i ≤ k, (a+t*e-i*d).Prime ∧ (a+t*e+i*d).Prime) : False := by
  let b := W+1
  have hb : W < b*e := calc
    W < b := Nat.lt_succ_self _
    _ = b*1 := (Nat.mul_one b).symm
    _ ≤ b*e := Nat.mul_le_mul_left b he
  have primes (t : ℕ) (ht : t ≤ 2*k) : (a+t*(b*e)).Prime := by
    rw [← Nat.mul_assoc]
    have bound := Nat.mul_le_mul_right b ht
    exact (terms (t*b) (by simpa [b,Nat.mul_assoc] using bound)).1
  have exceptional := (terms (k*b) (by change k*b ≤ 2*(k*b); omega)).2
  exact exceptional (by simpa only [Nat.mul_assoc] using centered_progression ha hb primes)

/-- The original conjecture requires an interior witness whenever both short searches fail. -/
theorem interior_necessary (hw : OMA.R_oeis_a092938_R1.H1) : H2 := by
  intro q hq hlarge hmod left center
  obtain ⟨p,hp,hpq,hr⟩ := hw q hq hmod
  have lo : 601 < p := by
    by_contra! hl
    exact left p hp hl hr
  have mid : p+601 < q := by
    by_contra! he
    apply center (q-p) (by omega) (by omega)
    exact ⟨by rwa [show q-(q-p)=p by omega], by rwa [show q+(q-p)=2*q-p by omega]⟩
  exact ⟨p,lo,mid,hp,hr⟩

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1.H1 := by
  intro finite tail q hq hmod
  by_cases hi : q ≤ 1000000
  · have hq2 := hq.two_le
    obtain ⟨p,hp,hl,hr,_⟩ := finite q (by omega) hi hmod
    exact ⟨p,hp,hl,hr⟩
  by_cases left : ∃ p : ℕ, p.Prime ∧ p ≤ 601 ∧ (2*q-p).Prime
  · obtain ⟨p,hp,hs,hr⟩ := left
    exact ⟨p,hp,by omega,hr⟩
  by_cases center : ∃ d : ℕ, 0 < d ∧ d ≤ 601 ∧ (q-d).Prime ∧ (q+d).Prime
  · obtain ⟨d,hd,hs,hl,hr⟩ := center
    exact ⟨q-d,hl,by omega,by rwa [show 2*q-(q-d)=q+d by omega]⟩
  obtain ⟨p,_,hl,hp,hr⟩ := tail q hq (by omega) hmod
    (fun p hp hl hr => left ⟨p,hp,hl,hr⟩) (fun d hd hs hh => center ⟨d,hd,hs,hh⟩)
  exact ⟨p,hp,by omega,hr⟩

end OMA.R_oeis_a092938_R1_H1_R2

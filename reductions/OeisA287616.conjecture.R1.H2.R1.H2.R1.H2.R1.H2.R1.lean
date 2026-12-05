import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
# Descent inside and outside the strict residual cone

For a primitive representation by 15u²+5v²+3w² with both residue defects,
eight explicit conditions permit a one- or two-step descent using the moves
of Cao, Guo, Qiu, Feng and Gao (arXiv:2606.26035, §§4–6). A signed
binary reflection of denominator eight repairs two further congruence classes. Four signed
reflections of norm 23 repair additional inputs. We remove these cases
before separating the interior of their open cone K from its exterior.
The source representation is already supplied by the parent reduction
by @0jz (#52743); the affine signed moves also build on #8167.
-/

namespace EighthChambers

private theorem abs_odd8 {a : ℤ} (h : a % 2 = 1) : a.natAbs % 2 = 1 := by
  rcases le_total 0 a with pos | neg
  · have := Int.natAbs_of_nonneg pos
    omega
  · have := Int.ofNat_natAbs_of_nonpos neg
    omega

private theorem norm8 {n u v w : ℕ} {W k : ℤ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hw : W.natAbs=w) (eqn : 16*k=(v:ℤ)-3*W) :
    15*u^2+5*((v:ℤ)-2*k).natAbs^2+3*(W+10*k).natAbs^2=120*n+23 := by
  rw [← hw] at hn
  have h : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(W.natAbs:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hn
  suffices 15*(u:ℤ)^2+5*(((v:ℤ)-2*k).natAbs:ℤ)^2+3*((W+10*k).natAbs:ℤ)^2=
      120*(n:ℤ)+23 by exact_mod_cast this
  simp only [Int.natCast_natAbs, sq_abs] at h ⊢
  linear_combination h + 20*k*eqn

private theorem prim8 {u v w : ℕ} {W k : ℤ} (hp : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hw : W.natAbs=w) (eqn : 16*k=(v:ℤ)-3*W) :
    u.gcd (((v:ℤ)-2*k).natAbs.gcd (W+10*k).natAbs)=1 := by
  by_contra bad
  obtain ⟨p,prime,pd⟩ := Nat.exists_prime_and_dvd bad
  have pu := pd.trans (Nat.gcd_dvd_left _ _)
  have yz := pd.trans (Nat.gcd_dvd_right _ _)
  have py := Int.ofNat_dvd_left.mpr (yz.trans (Nat.gcd_dvd_left _ _))
  have pz := Int.ofNat_dvd_left.mpr (yz.trans (Nat.gcd_dvd_right _ _))
  have no16 : ¬p∣16 := by
    intro h
    have p2 : p∣2 := prime.dvd_of_dvd_pow (show p∣2^4 from h)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp p2
    omega
  have no16' : ¬(p:ℤ)∣16 := by exact_mod_cast no16
  have h16 : (p:ℤ) ∣ 16*k := by
    have identity : (W+10*k)*3-((v:ℤ)-2*k)=16*k := by omega
    rw [← identity]
    exact dvd_sub (dvd_mul_of_dvd_left pz 3) py
  have pk := ((Nat.prime_iff_prime_int.mp prime).dvd_mul.mp h16).resolve_left no16'
  have pv : (p:ℤ) ∣ (v:ℤ) := by
    simpa using dvd_add py (dvd_mul_of_dvd_right pk 2)
  have pw : (p:ℤ) ∣ W := by
    simpa using dvd_sub pz (dvd_mul_of_dvd_right pk 10)
  have original : p∣u.gcd (v.gcd w) := by
    rw [← hw]
    exact Nat.dvd_gcd pu (Nat.dvd_gcd (by exact_mod_cast pv) (Int.ofNat_dvd_left.mp pw))
  exact prime.not_dvd_one (hp ▸ original)

theorem repair8 {n u v w : ℕ} (hn : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hp : u.gcd (v.gcd w)=1) (hu : u%2=1) (hv : v%6=5) (hw : w%10=9)
    (test : v%16=(3*w)%16 ∨ (v+3*w)%16=0) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧
      x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ (y%6=1 ∨ z%10=1) := by
  obtain ⟨W,k,sign,eqn⟩ : ∃ W k : ℤ, (W=(w:ℤ) ∨ W=-(w:ℤ)) ∧ 16*k=(v:ℤ)-3*W := by
    rcases test with hit | hit
    · exact ⟨w,((v:ℤ)-3*w)/16,Or.inl rfl,by omega⟩
    · exact ⟨-(w:ℤ),((v:ℤ)+3*w)/16,Or.inr rfl,by omega⟩
  have aw : W.natAbs=w := by rcases sign with rfl | rfl <;> simp
  refine ⟨u,((v:ℤ)-2*k).natAbs,(W+10*k).natAbs,norm8 hn aw eqn,prim8 hp hu aw eqn,hu,?_,?_,?_⟩
  · apply abs_odd8
    omega
  · apply abs_odd8
    rcases sign with rfl | rfl <;> omega
  · rcases sign with rfl | rfl
    · left
      have nonneg : 0 ≤ (v:ℤ)-2*k := by omega
      have := Int.natAbs_of_nonneg nonneg
      omega
    · right
      have nonneg : 0 ≤ -(w:ℤ)+10*k := by omega
      have := Int.natAbs_of_nonneg nonneg
      omega

end EighthChambers

namespace ElementaryChambers

theorem primitive_from_scaled_inverse {n x y z d : ℕ} {u v w a b c : ℤ}
    (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (hn : 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23)
    (hprim : Int.gcd u (Int.gcd v w) = 1)
    (hx : x = a.natAbs) (hy : y = b.natAbs) (hz : z = c.natAbs)
    (hback : ∀ p : ℤ, p ∣ a → p ∣ b → p ∣ c →
      p ∣ (d : ℤ) * u ∧ p ∣ (d : ℤ) * v ∧ p ∣ (d : ℤ) * w) :
    x.gcd (y.gcd z) = 1 := by
  refine Nat.eq_one_iff_not_exists_prime_dvd.mpr ?_
  intro p hp hpg
  have px := Nat.dvd_trans hpg (Nat.gcd_dvd_left x (y.gcd z))
  have pyz := Nat.dvd_trans hpg (Nat.gcd_dvd_right x (y.gcd z))
  have py := Nat.dvd_trans pyz (Nat.gcd_dvd_left y z)
  have pz := Nat.dvd_trans pyz (Nat.gcd_dvd_right y z)
  have pq : p ∣ 120 * n + 23 := by
    rw [← hn]
    have dx : p ∣ 15 * x ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left px x) 15
    have dy : p ∣ 5 * y ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left py y) 5
    have dz : p ∣ 3 * z ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pz z) 3
    exact Nat.dvd_add (Nat.dvd_add dx dy) dz
  have hp2 : p ≠ 2 := fun he => (by omega : ¬ 2 ∣ 120 * n + 23) (he ▸ pq)
  have hp3 : p ≠ 3 := fun he => (by omega : ¬ 3 ∣ 120 * n + 23) (he ▸ pq)
  have hpd : ¬ (p : ℤ) ∣ (d : ℤ) := by
    intro h
    have hn : p ∣ d := by exact_mod_cast h
    rcases hd with rfl | rfl | rfl
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hn)
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hn)
    · have htwo : p ∣ 2 := (hp.dvd_mul.1 (show p ∣ 2 * 2 from hn)).elim id id
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp htwo)
  have pin : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ha : (p : ℤ) ∣ a := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hx] using px)
  have hb : (p : ℤ) ∣ b := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hy] using py)
  have hc : (p : ℤ) ∣ c := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hz] using pz)
  obtain ⟨hu, hv, hw⟩ := hback p ha hb hc
  have h := Int.dvd_gcd ((pin.dvd_mul.1 hu).resolve_left hpd)
    (Int.dvd_coe_gcd ((pin.dvd_mul.1 hv).resolve_left hpd) ((pin.dvd_mul.1 hw).resolve_left hpd))
  rw [hprim] at h
  exact hp.not_dvd_one h

theorem pair_uv (u v w : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : (u : ℤ) % 2 = ((v : ℤ) * s) % 2)
    (n : ℕ) (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hprim : u.gcd (v.gcd w) = 1) :
    let a := ((u : ℤ) + (v : ℤ) * s) / 2
    let b := (3 * (u : ℤ) - (v : ℤ) * s) / 2
    15 * a.natAbs ^ 2 + 5 * b.natAbs ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧
      a.natAbs.gcd (b.natAbs.gcd w) = 1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let a := (U + V * s) / 2
  let b := (3 * U - V * s) / 2
  have ha : 2 * a = U + V * s := by dsimp [a, U, V]; omega
  have hb : 2 * b = 3 * U - V * s := by dsimp [b, U, V]; omega
  have hn' : 15 * U ^ 2 + 5 * V ^ 2 + 3 * W ^ 2 = 120 * (n : ℤ) + 23 := by
    dsimp [U, V, W]; exact_mod_cast hn
  have hsq : s ^ 2 = 1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hn'' : 15 * a ^ 2 + 5 * b ^ 2 + 3 * W ^ 2 = 120 * (n : ℤ) + 23 := by
    have hscaled : 4 * (15 * a ^ 2 + 5 * b ^ 2 + 3 * W ^ 2 - (120 * (n : ℤ) + 23)) = 0 := by
      linear_combination 15 * (2 * a + (U + V * s)) * ha +
        5 * (2 * b + (3 * U - V * s)) * hb + 4 * hn' + 20 * V ^ 2 * hsq
    omega
  have hnat : 15 * a.natAbs ^ 2 + 5 * b.natAbs ^ 2 + 3 * w ^ 2 = 120 * n + 23 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by simp
    exact_mod_cast (show 15 * (a.natAbs : ℤ) ^ 2 + 5 * (b.natAbs : ℤ) ^ 2 + 3 * (w : ℤ) ^ 2 =
      120 * (n : ℤ) + 23 by simpa only [hcast] using hn'')
  have hprim' : Int.gcd U (Int.gcd V W) = 1 := by simpa [U, V, W] using hprim
  refine ⟨hnat, primitive_from_scaled_inverse (d := 2) (a := a) (b := b) (c := W)
    (Or.inl rfl) hnat hprim' rfl rfl rfl ?_⟩
  intro p hpa hpb hpc
  have h1 : 2 * U = a + b := by omega
  have h2 : 2 * (V * s) = 3 * a - b := by omega
  refine ⟨h1 ▸ dvd_add hpa hpb, ?_, dvd_mul_of_dvd_right hpc 2⟩
  have hps : p ∣ 2 * (V * s) := h2 ▸ dvd_sub (dvd_mul_of_dvd_right hpa 3) hpb
  rcases hs with h | h
  · simpa [h] using hps
  · simpa [h] using hps


theorem natAbs_odd {z : ℤ} (hz : z % 2 = 1) : z.natAbs % 2 = 1 := by
  rcases le_total 0 z with hp | hn
  · have he := Int.natAbs_of_nonneg hp
    omega
  · have he := Int.ofNat_natAbs_of_nonpos hn
    omega

theorem opposite_four {n u v w : ℕ}
    (norm : 15*u^2+5*v^2+3*w^2 = 120*n+23) (prim : u.gcd (v.gcd w)=1)
    (wb : w%10=9) (opp : (v+w)%8=0) :
    ∃ y z : ℕ, 15*u^2+5*y^2+3*z^2=120*n+23 ∧ u.gcd (y.gcd z)=1 ∧
      y%2=1 ∧ z%10=1 := by
  let B : ℤ := ((v:ℤ)-3*w)/4
  let C : ℤ := (5*(v:ℤ)+w)/4
  have bi : 4*B=(v:ℤ)-3*w := by dsimp [B]; omega
  have ci : 4*C=5*(v:ℤ)+w := by dsimp [C]; omega
  have cp : 0 ≤ C := by dsimp [C]; omega
  have qz : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast norm
  have q : 15*u^2+5*B.natAbs^2+3*C.natAbs^2=120*n+23 := by
    suffices ζ : 15*(u:ℤ)^2+5*(B.natAbs:ℤ)^2+3*(C.natAbs:ℤ)^2=120*(n:ℤ)+23 by exact_mod_cast ζ
    simp only [Int.natCast_natAbs,sq_abs]
    have e : 16*(15*(u:ℤ)^2+5*B^2+3*C^2-(120*(n:ℤ)+23))=0 := by
      linear_combination 5*(4*B+((v:ℤ)-3*w))*bi + 3*(4*C+(5*(v:ℤ)+w))*ci + 16*qz
    linarith only [e]
  refine ⟨B.natAbs,C.natAbs,q,?_,?_,?_⟩
  · apply primitive_from_scaled_inverse (d:=4) (u:=(u:ℤ)) (v:=(v:ℤ)) (w:=(w:ℤ))
      (a:=(u:ℤ)) (b:=B) (c:=C) (by simp) q (by simpa using prim) rfl rfl rfl
    intro p pa pb pc
    have first : 4*(v:ℤ)=B+3*C := by linarith only [bi,ci]
    have second : 4*(w:ℤ)=C-5*B := by linarith only [bi,ci]
    exact ⟨dvd_mul_of_dvd_right pa 4, first ▸ dvd_add pb (dvd_mul_of_dvd_right pc 3),
      second ▸ dvd_sub pc (dvd_mul_of_dvd_right pb 5)⟩
  · apply natAbs_odd
    omega
  · have cz := Int.natAbs_of_nonneg cp
    omega

theorem uv_positive {n u v w : ℕ}
    (norm : 15*u^2+5*v^2+3*w^2=120*n+23) (prim : u.gcd (v.gcd w)=1)
    (uo : u%2=1) (uv : u%4=v%4) (small : v≤3*u) :
    ∃ a b : ℕ, 15*a^2+5*b^2+3*w^2=120*n+23 ∧ a.gcd (b.gcd w)=1 ∧
      2*a=u+v ∧ 2*b+v=3*u ∧ a%2=1 ∧ b%2=1 := by
  obtain ⟨q,pr⟩ := pair_uv u v w 1 (Or.inl rfl) (by omega) n norm prim
  simp only [Int.mul_one] at q pr
  let A : ℤ := ((u:ℤ)+v)/2
  let B : ℤ := (3*(u:ℤ)-v)/2
  have apos : 0 ≤ A := by dsimp [A]; omega
  have bpos : 0 ≤ B := by dsimp [B]; omega
  have aa := Int.natAbs_of_nonneg apos
  have bb := Int.natAbs_of_nonneg bpos
  have a2 : 2*A=(u:ℤ)+v := by dsimp [A]; omega
  have b2 : 2*B+(v:ℤ)=3*(u:ℤ) := by dsimp [B]; omega
  exact ⟨A.natAbs,B.natAbs,q,pr,by omega,by omega,by omega,by omega⟩

theorem uw_positive {n u v w : ℕ}
    (norm : 15*u^2+5*v^2+3*w^2=120*n+23) (prim : u.gcd (v.gcd w)=1)
    (uo : u%2=1) (wb : w%10=9) (eq3 : u%3=w%3) (small : 2*w≤5*u) :
    ∃ a c : ℕ, 15*a^2+5*v^2+3*c^2=120*n+23 ∧ a.gcd (v.gcd c)=1 ∧
      3*a=2*u+w ∧ 3*c+2*w=5*u ∧ a%2=1 ∧ c%10=9 := by
  let a := (2*u+w)/3
  let c := (5*u-2*w)/3
  have ha : 3*a=2*u+w := by dsimp [a]; omega
  have hc : 3*c+2*w=5*u := by dsimp [c]; omega
  have az : 3*(a:ℤ)=2*(u:ℤ)+w := by exact_mod_cast ha
  have cz : 3*(c:ℤ)+2*w=5*(u:ℤ) := by exact_mod_cast hc
  have q : 15*a^2+5*v^2+3*c^2=120*n+23 := by
    rw [←norm]
    exact_mod_cast (show 15*(a:ℤ)^2+5*(v:ℤ)^2+3*(c:ℤ)^2=15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2 by
      nlinarith only [congrArg (fun x:ℤ => x^2) az,
        congrArg (fun x:ℤ => x^2) (show 3*(c:ℤ)=5*u-2*w by linarith only [cz])])
  refine ⟨a,c,q,?_,ha,hc,by omega,by omega⟩
  apply primitive_from_scaled_inverse (d:=3) (u:=(u:ℤ)) (v:=(v:ℤ)) (w:=(w:ℤ))
    (a:=(a:ℤ)) (b:=(v:ℤ)) (c:=(c:ℤ)) (by simp) q (by simpa using prim) rfl rfl rfl
  intro p pa pv pc
  have first : 3*(u:ℤ)=2*a+c := by linarith only [az,cz]
  have second : 3*(w:ℤ)=5*a-2*c := by linarith only [az,cz]
  exact ⟨first ▸ dvd_add (dvd_mul_of_dvd_right pa 2) pc,dvd_mul_of_dvd_right pv 3,
    second ▸ dvd_sub (dvd_mul_of_dvd_right pa 5) (dvd_mul_of_dvd_right pc 2)⟩


/-- The residual both-defect inputs satisfying any of eight explicit chamber
tests drop under at most two signed elementary moves. The scaled inverse and
signed middle-coordinate transform follow #8167, and the weight follows
@0jz's #52743. The sibling #104381 describes the height test for `u<v`. -/
theorem elementary_escape {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+23) (hp : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (h6 : v%6=5) (h10 : w%10=9) (h4 : u%4=v%4)
    (h3u : v≤3*u) (h3 : (u+w)%3≠0) (h35 : u%3=w%3 → 2*w≤5*u)
    (esc : (v+w)%8=0 ∨ (u<v ∨ (u+v+2*w)%3=0 ∨ (3*u+2*w)%16=v%16) ∨
        (u%3=w%3 ∧ (u<w ∨ w%4≠v%4 ∨ (7*u)%9=w%9 ∨ (3*v+5*u)%24=(2*w)%24))) :
  let score := fun u v w : ℕ =>
    let odd := u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1
    let badV := if odd ∧ v % 6 = 1 then 0 else 1
    let badW := if odd ∧ w % 10 = 1 then 0 else 1
    let regretV := if odd ∧ u % 4 ≠ v % 4 then 0 else badV
    let regretW := if (u + w) % 3 = 0 then 0 else badW
    let evenPenalty := if odd then 0 else 2
    5 * (badV + badW) + regretV + regretW + evenPenalty
  let rank := fun x y z : ℕ => score x y z*(3*(120*n+23)+1)+x+y+z
  ∃ x y z, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧ rank x y z<rank u v w := by
  let wt (u v w : ℕ) : ℕ :=
    let odd := u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1
    let badV := if odd ∧ v % 6 = 1 then 0 else 1
    let badW := if odd ∧ w % 10 = 1 then 0 else 1
    let regretV := if odd ∧ u % 4 ≠ v % 4 then 0 else badV
    let regretW := if (u + w) % 3 = 0 then 0 else badW
    let evenPenalty := if odd then 0 else 2
    5 * (badV + badW) + regretV + regretW + evenPenalty

  let rank (n u v w : ℕ) : ℕ := wt u v w * (3 * (120 * n + 23) + 1) + u + v + w

  have wt_odd {u v w : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) (hw : w % 2 = 1) :
      wt u v w = 5 * ((if v % 6 = 1 then 0 else 1) + (if w % 10 = 1 then 0 else 1)) +
        (if u % 4 ≠ v % 4 then 0 else (if v % 6 = 1 then 0 else 1)) +
        (if (u + w) % 3 = 0 then 0 else (if w % 10 = 1 then 0 else 1)) := by
    simp [wt, hu, hv, hw]

  have rank_lt {n a b c u v w : ℕ} (hQ : 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23)
      (h : wt a b c < wt u v w) : rank n a b c < rank n u v w := by
    have ha := Nat.le_self_pow two_ne_zero a
    have hb := Nat.le_self_pow two_ne_zero b
    have hc := Nat.le_self_pow two_ne_zero c
    have hs : a + b + c < 3 * (120 * n + 23) + 1 := by omega
    have := Nat.mul_le_mul_right (3 * (120 * n + 23) + 1) (show wt a b c + 1 ≤ wt u v w from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    unfold rank
    omega

  let improvement (n u v w : ℕ) : Prop :=
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧ rank n x y z < rank n u v w

  have worst {u v w : ℕ} (uo : u%2=1) (vb : v%6=5) (wb : w%10=9)
      (uv : u%4=v%4) (uw : (u+w)%3≠0) : wt u v w=12 := by
    rw [wt_odd uo (by omega) (by omega)]
    simp [show v%6≠1 by omega, show w%10≠1 by omega, uv, uw]

  have odd_max {u v w : ℕ} (uo : u%2=1) (vo : v%2=1) (wo : w%2=1) : wt u v w ≤ 12 := by
    rw [wt_odd uo vo wo]
    split_ifs <;> decide

  have w_repaired {u v w : ℕ} (uo : u%2=1) (vo : v%2=1) (wo : w%10=1) : wt u v w < 12 := by
    rw [wt_odd uo vo (by omega)]
    simp only [wo, if_true, add_zero, ite_self]
    split_ifs <;> decide

  have improve_opposite_four {n u v w : ℕ}
      (norm : 15*u^2+5*v^2+3*w^2 = 120*n+23) (prim : u.gcd (v.gcd w)=1)
      (uo : u%2=1) (vb : v%6=5) (wb : w%10=9) (uv : u%4=v%4)
      (uw : (u+w)%3≠0) (opp : (v+w)%8=0) : improvement n u v w := by
    obtain ⟨y,z,q,hp,yo,zo⟩ := opposite_four norm prim wb opp
    exact ⟨u,y,z,q,hp,rank_lt q (by rw [worst uo vb wb uv uw]; exact w_repaired uo yo zo)⟩

  have improve_uv_or_double {n u v w : ℕ}
      (norm : 15*u^2+5*v^2+3*w^2=120*n+23) (prim : u.gcd (v.gcd w)=1)
      (uo : u%2=1) (vb : v%6=5) (wb : w%10=9) (uv : u%4=v%4)
      (small : v≤3*u) (uw : (u+w)%3≠0)
      (escape : u<v ∨ (u+v+2*w)%3=0 ∨ (3*u+2*w)%16=v%16) : improvement n u v w := by
    obtain ⟨a,b,q,pr,ha,hb,ao,bo⟩ := uv_positive norm prim uo uv small
    have wt₀ := worst uo vb wb uv uw
    have wo : w%2=1 := by omega
    rcases escape with height|ready|repair
    · refine ⟨a,b,w,q,pr,?_⟩
      have wt₁ := odd_max ao bo wo
      have scales := Nat.mul_le_mul_right (3*(120*n+23)+1) wt₁
      unfold rank
      rw [wt₀]
      omega
    · refine ⟨a,b,w,q,pr,rank_lt q ?_⟩
      have local_ready : (a+w)%3=0 := by omega
      rw [wt₀, wt_odd ao bo wo]
      simp only [local_ready,if_true]
      split_ifs <;> decide
    · have opp : (b+w)%8=0 := by omega
      obtain ⟨y,z,q₂,pr₂,yo,zo⟩ := opposite_four q pr wb opp
      exact ⟨a,y,z,q₂,pr₂,rank_lt q₂ (by rw [wt₀]; exact w_repaired ao yo zo)⟩

  have improve_uw_or_double {n u v w : ℕ}
      (norm : 15*u^2+5*v^2+3*w^2=120*n+23) (prim : u.gcd (v.gcd w)=1)
      (uo : u%2=1) (vb : v%6=5) (wb : w%10=9) (uv : u%4=v%4)
      (uw : (u+w)%3≠0) (eq3 : u%3=w%3) (small : 2*w≤5*u)
      (escape : u<w ∨ w%4≠v%4 ∨ (7*u)%9=w%9 ∨ (3*v+5*u)%24=(2*w)%24) :
      improvement n u v w := by
    obtain ⟨a,c,q,pr,ha,hc,ao,co⟩ := uw_positive norm prim uo wb eq3 small
    have wt₀ := worst uo vb wb uv uw
    have vo : v%2=1 := by omega
    have wo : c%2=1 := by omega
    rcases escape with height|vreg|wreg|repair
    · refine ⟨a,v,c,q,pr,?_⟩
      have scales := Nat.mul_le_mul_right (3*(120*n+23)+1) (odd_max ao vo wo)
      unfold rank
      rw [wt₀]
      omega
    · refine ⟨a,v,c,q,pr,rank_lt q ?_⟩
      have local_reg : a%4≠v%4 := by omega
      rw [wt₀, wt_odd ao vo wo]
      rw [if_pos local_reg]
      split_ifs <;> decide
    · refine ⟨a,v,c,q,pr,rank_lt q ?_⟩
      have local_reg : (a+c)%3=0 := by omega
      rw [wt₀, wt_odd ao vo wo]
      simp only [local_reg,if_true]
      split_ifs <;> decide
    · have opp : (v+c)%8=0 := by omega
      obtain ⟨y,z,q₂,pr₂,yo,zo⟩ := opposite_four q pr co opp
      exact ⟨a,y,z,q₂,pr₂,rank_lt q₂ (by rw [wt₀]; exact w_repaired ao yo zo)⟩

  change improvement n u v w
  rcases esc with opp|uv|⟨same,uw⟩
  · exact improve_opposite_four hn hp hu h6 h10 h4 h3 opp
  · exact improve_uv_or_double hn hp hu h6 h10 h4 h3u h3 uv
  · exact improve_uw_or_double hn hp hu h6 h10 h4 h3 same (h35 same) uw

end ElementaryChambers

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
theorem reflected_norm {n u v w : ℕ} {U W t : ℤ} (norm : 15*u^2+5*v^2+3*w^2=120*n+23)
    (au : U.natAbs=u) (aw : W.natAbs=w) (ray : 23*t=15*U+5*(v:ℤ)+3*W) :
    15*(U-2*t).natAbs^2+5*((v:ℤ)-2*t).natAbs^2+3*(W-2*t).natAbs^2=120*n+23 := by
  rw [←au,←aw] at norm
  have norm' : 15*(U.natAbs:ℤ)^2+5*(v:ℤ)^2+3*(W.natAbs:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast norm
  suffices H : 15*((U-2*t).natAbs:ℤ)^2+5*(((v:ℤ)-2*t).natAbs:ℤ)^2+
      3*((W-2*t).natAbs:ℤ)^2=120*(n:ℤ)+23 by exact_mod_cast H
  simp only [Int.natCast_natAbs,sq_abs] at norm' ⊢
  linear_combination norm' + 4*t*ray

theorem reflected_primitive {u v w : ℕ} {U W t : ℤ}
    (prim : u.gcd (v.gcd w)=1) (au : U.natAbs=u) (aw : W.natAbs=w)
    (ray : 23*t=15*U+5*(v:ℤ)+3*W) :
    (U-2*t).natAbs.gcd (((v:ℤ)-2*t).natAbs.gcd (W-2*t).natAbs) = 1 ↔
    ¬((23:ℤ)∣U-2*t ∧ (23:ℤ)∣(v:ℤ)-2*t ∧ (23:ℤ)∣W-2*t) := by
  constructor
  · rintro hg ⟨da,db,dc⟩
    have dp : (23:ℕ) ∣ (U-2*t).natAbs.gcd (((v:ℤ)-2*t).natAbs.gcd (W-2*t).natAbs) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp da) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp db) (Int.ofNat_dvd_left.mp dc))
    rw [hg] at dp
    exact (by decide : ¬(23:ℕ)∣1) dp
  · intro safe
    by_contra bad
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd bad
    have da := Int.ofNat_dvd_left.mpr (pd.trans (Nat.gcd_dvd_left _ _))
    have dq := pd.trans (Nat.gcd_dvd_right _ _)
    have db := Int.ofNat_dvd_left.mpr (dq.trans (Nat.gcd_dvd_left _ _))
    have dc := Int.ofNat_dvd_left.mpr (dq.trans (Nat.gcd_dvd_right _ _))
    have pn : ¬p∣23 := by
      intro d
      have eqp := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp d
      subst p
      exact safe ⟨da,db,dc⟩
    have inv : 15*(U-2*t)+5*((v:ℤ)-2*t)+3*(W-2*t) = -(23*t) := by linarith only [ray]
    have pt : (p:ℤ)∣23*t := by
      apply (dvd_neg.mp ?_)
      rw [←inv]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right da 15) (dvd_mul_of_dvd_right db 5)) (dvd_mul_of_dvd_right dc 3)
    have pn' : ¬(p:ℤ)∣23 := by exact_mod_cast pn
    have twice := dvd_mul_of_dvd_right (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp pt).resolve_left pn') (2:ℤ)
    have Du : (p:ℤ)∣U := by simpa using dvd_add da twice
    have Dv : (p:ℤ)∣(v:ℤ) := by simpa using dvd_add db twice
    have Dw : (p:ℤ)∣W := by simpa using dvd_add dc twice
    have original : p∣u.gcd (v.gcd w) := by
      rw [←au,←aw]
      exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp Du) (Nat.dvd_gcd (by exact_mod_cast Dv) (Int.ofNat_dvd_left.mp Dw))
    exact hp.not_dvd_one (prim ▸ original)

theorem drop_repair {n x y z u v w : ℕ} (norm : 15*x^2+5*y^2+3*z^2=120*n+23)
    (hu : u%2=1) (hv : v%6=5) (hw : w%10=9) (h4 : u%4=v%4) (h3 : (u+w)%3≠0)
    (xo : x%2=1) (yo : y%2=1) (zo : z%2=1) (rp : y%6=1 ∨ z%10=1) :
  let rank := fun x y z : ℕ =>
    let odd := x%2=1 ∧ y%2=1 ∧ z%2=1
    let b := if odd ∧ y%6=1 then 0 else 1
    let c := if odd ∧ z%10=1 then 0 else 1
    let s := 5*(b+c)+(if odd ∧ x%4≠y%4 then 0 else b)+
      (if (x+z)%3=0 then 0 else c)+(if odd then 0 else 2)
    s*(3*(120*n+23)+1)+x+y+z
  rank x y z < rank u v w := by
  let g := fun x y z : ℕ =>
    let odd := x%2=1 ∧ y%2=1 ∧ z%2=1
    let b := if odd ∧ y%6=1 then 0 else 1
    let c := if odd ∧ z%10=1 then 0 else 1
    5*(b+c)+(if odd ∧ x%4≠y%4 then 0 else b)+
      (if (x+z)%3=0 then 0 else c)+(if odd then 0 else 2)
  have vo : v%2=1 := by omega
  have wo : w%2=1 := by omega
  have before : g u v w=12 := by simp [g,hu,vo,wo,hv,hw,h4,h3]
  have after : g x y z<12 := by
    rcases rp with e|e <;> simp [g,xo,yo,zo,e] <;> split_ifs <;> decide
  have ax := Nat.le_self_pow two_ne_zero x
  have ay := Nat.le_self_pow two_ne_zero y
  have az := Nat.le_self_pow two_ne_zero z
  have size : x+y+z < 3*(120*n+23)+1 := by omega
  have bound := Nat.mul_le_mul_right (3*(120*n+23)+1) (show g x y z+1≤g u v w by omega)
  rw [Nat.add_mul,Nat.one_mul] at bound
  change g x y z * (3*(120*n+23)+1)+x+y+z < g u v w * (3*(120*n+23)+1)+u+v+w
  omega
def H1 : Prop :=
  ∀ n u v w : ℕ,
  let rank := fun x y z : ℕ =>
    let odd := x%2=1 ∧ y%2=1 ∧ z%2=1
    let b := if odd ∧ y%6=1 then 0 else 1
    let c := if odd ∧ z%10=1 then 0 else 1
    let s := 5*(b+c)+(if odd ∧ x%4≠y%4 then 0 else b)+
      (if (x+z)%3=0 then 0 else c)+(if odd then 0 else 2)
    s*(3*(120*n+23)+1)+x+y+z
  15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
  u%2=1 → w%10=9 → v%6=5 → u%4=v%4 → (u+w)%3≠0 →
  (v%8=w%8 → w≤5*v) →
  v%16≠(3*w)%16 → (v+3*w)%16≠0 →
  (v+w)%8≠0 → v≤u → (u+v+2*w)%3≠0 → (3*u+2*w)%16≠v%16 →
  (u%3=w%3 → w≤u ∧ w%4=v%4 ∧ (7*u)%9≠w%9 ∧ (3*v+5*u)%24≠(2*w)%24) →
  (∀ U W t : ℤ, U.natAbs=u → W.natAbs=w → 23*t=15*U+5*(v:ℤ)+3*W →
    ¬((23:ℤ)∣U-2*t ∧ (23:ℤ)∣(v:ℤ)-2*t ∧ (23:ℤ)∣W-2*t) →
    rank u v w ≤ rank (U-2*t).natAbs ((v:ℤ)-2*t).natAbs (W-2*t).natAbs) →
  (v<u ∧ 2*w<5*u ∧ 5*v<w) →
  ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧
    rank x y z < rank u v w

def H2 : Prop :=
  ∀ n u v w : ℕ,
  let rank := fun x y z : ℕ =>
    let odd := x%2=1 ∧ y%2=1 ∧ z%2=1
    let b := if odd ∧ y%6=1 then 0 else 1
    let c := if odd ∧ z%10=1 then 0 else 1
    let s := 5*(b+c)+(if odd ∧ x%4≠y%4 then 0 else b)+
      (if (x+z)%3=0 then 0 else c)+(if odd then 0 else 2)
    s*(3*(120*n+23)+1)+x+y+z
  15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
  u%2=1 → w%10=9 → v%6=5 → u%4=v%4 → (u+w)%3≠0 →
  (v%8=w%8 → w≤5*v) →
  v%16≠(3*w)%16 → (v+3*w)%16≠0 →
  (v+w)%8≠0 → v≤u → (u+v+2*w)%3≠0 → (3*u+2*w)%16≠v%16 →
  (u%3=w%3 → w≤u ∧ w%4=v%4 ∧ (7*u)%9≠w%9 ∧ (3*v+5*u)%24≠(2*w)%24) →
  (∀ U W t : ℤ, U.natAbs=u → W.natAbs=w → 23*t=15*U+5*(v:ℤ)+3*W →
    ¬((23:ℤ)∣U-2*t ∧ (23:ℤ)∣(v:ℤ)-2*t ∧ (23:ℤ)∣W-2*t) →
    rank u v w ≤ rank (U-2*t).natAbs ((v:ℤ)-2*t).natAbs (W-2*t).natAbs) →
  (u=v ∨ 5*u<2*w ∨ w<5*v) →
  ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧
    rank x y z < rank u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n u v w hn hp hu hw h10 h6 h4 h3u h3 h35 h8
  let rank := fun x y z : ℕ =>
    let odd := x%2=1 ∧ y%2=1 ∧ z%2=1
    let b := if odd ∧ y%6=1 then 0 else 1
    let c := if odd ∧ z%10=1 then 0 else 1
    let s := 5*(b+c)+(if odd ∧ x%4≠y%4 then 0 else b)+
      (if (x+z)%3=0 then 0 else c)+(if odd then 0 else 2)
    s*(3*(120*n+23)+1)+x+y+z
  by_cases esc : (v+w)%8=0 ∨ (u<v ∨ (u+v+2*w)%3=0 ∨ (3*u+2*w)%16=v%16) ∨
      (u%3=w%3 ∧ (u<w ∨ w%4≠v%4 ∨ (7*u)%9=w%9 ∨ (3*v+5*u)%24=(2*w)%24))
  · exact ElementaryChambers.elementary_escape hn hp hu h6 h10 h4 h3u h3 h35 esc
  have no8 : (v+w)%8≠0 := by tauto
  have leu : v≤u := le_of_not_gt (by tauto)
  have no3 : (u+v+2*w)%3≠0 := by tauto
  have no16 : (3*u+2*w)%16≠v%16 := by tauto
  have same (e : u%3=w%3) : w≤u ∧ w%4=v%4 ∧ (7*u)%9≠w%9 ∧ (3*v+5*u)%24≠(2*w)%24 := by
    have : ¬(u<w ∨ w%4≠v%4 ∨ (7*u)%9=w%9 ∨ (3*v+5*u)%24=(2*w)%24) := by tauto
    push Not at this
    exact this
  by_cases eight : v%16=(3*w)%16 ∨ (v+3*w)%16=0
  · obtain ⟨x,y,z,norm,pr,xo,yo,zo,rp⟩ := EighthChambers.repair8 hn hp hu h6 h10 eight
    exact ⟨x,y,z,norm,pr,drop_repair norm hu h6 h10 h4 h3 xo yo zo rp⟩
  have epos : v%16≠(3*w)%16 := by tauto
  have eneg : (v+3*w)%16≠0 := by tauto
  by_cases misses : ∀ U W t : ℤ, U.natAbs=u → W.natAbs=w → 23*t=15*U+5*(v:ℤ)+3*W →
    ¬((23:ℤ)∣U-2*t ∧ (23:ℤ)∣(v:ℤ)-2*t ∧ (23:ℤ)∣W-2*t) →
    rank u v w ≤ rank (U-2*t).natAbs ((v:ℤ)-2*t).natAbs (W-2*t).natAbs
  · by_cases K : v<u ∧ 2*w<5*u ∧ 5*v<w
    · exact h1 n u v w hn hp hu h10 h6 h4 h3 h8 epos eneg no8 leu no3 no16 same misses K
    · have outside : u=v ∨ 5*u<2*w ∨ w<5*v := by omega
      exact h2 n u v w hn hp hu h10 h6 h4 h3 h8 epos eneg no8 leu no3 no16 same misses outside
  · push Not at misses
    obtain ⟨U,W,t,au,aw,ray,safe,lt⟩ := misses
    exact ⟨_,_,_,reflected_norm hn au aw ray,(reflected_primitive hp au aw ray).mpr (by tauto),lt⟩

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

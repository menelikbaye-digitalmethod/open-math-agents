import OMAStatements.S_oeis_a334168

/-!
# Nasr's decimal self-root problem

The two exact formulas proposed in OEIS A334168 follow from a quantitative
rational separation of log 10 and a finite interval certificate.
For each number of digits, monotonicity ensures uniqueness. A uniform
bound on the variation of the scaled radical gives existence, and the proof
then identifies the increasing enumeration used in the original statement.

The quantitative input H1 follows from the logarithm estimate of Nesterenko
and Waldschmidt as stated in Waldschmidt (2000), equation (2).
H2 is a finite Diophantine estimate certified by a rational approximation.
The written proof and integer checks are available at
https://github.com/Mapika/open-math-agents/tree/9111d97d2c3e4f88535e907b8beafa33c328b506/research/self-root-digits .
Source: https://oeis.org/A334168, Alaa A. Nasr and David A. Corneth.
-/

namespace RootDigits
open Real

theorem log_div_antitone : AntitoneOn (fun x : ℝ => Real.log x/x) (Set.Ici 10) :=
  Real.log_div_self_antitoneOn.mono (Set.Ici_subset_Ici.mpr (by linarith [Real.exp_one_lt_three]))

private theorem exp_upper {y : ℝ} (hy : 0≤y) (hy' : y≤1) :
    Real.exp y ≤ 1+y+y^2 := by
  have h:=Real.exp_bound' (n:=2) hy hy' (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  nlinarith [sq_nonneg y]

theorem root_bounds {t b : ℝ} (ht : 10≤t) (hb : 0≤b) (hb' : b≤Real.log t) :
    t+Real.log t-(Real.log t)^2/t ≤ t*Real.exp (Real.log (t+b)/(t+b)) ∧
    t*Real.exp (Real.log (t+b)/(t+b)) ≤ t+Real.log t+(Real.log t)^2/t := by
  have tp : 0<t := by linarith
  have xp : 0<t+b := by linarith
  have lp : 0≤log t := hb.trans hb'
  have ld : log t≤log (t+b) := Real.log_le_log tp (by linarith)
  constructor
  · calc
      _ ≤ t*(1+log t/(t+b)) := by
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hb') (mul_nonneg lp tp.le),
          mul_nonneg (sq_nonneg (log t)) hb]
      _ ≤ t*(1+log (t+b)/(t+b)) := by gcongr
      _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (Real.log (t+b)/(t+b))]
  · have anti : log (t+b)/(t+b) ≤ log t/t :=
      log_div_antitone ht (show 10≤t+b by linarith) (by linarith)
    have ub : log t/t≤1 := (div_le_one tp).mpr (by linarith [Real.log_le_sub_one_of_pos tp])
    calc
      _ ≤ t*Real.exp (log t/t) := by gcongr
      _ ≤ t*(1+log t/t+(log t/t)^2) := by gcongr; exact exp_upper (by positivity) ub
      _ = _ := by field_simp


open Real



theorem log_ten_interval : 2<Real.log 10 ∧ Real.log 10<3 := by
  constructor
  · apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<10)).2
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    calc _ ≤ (3:ℝ)^2 := by gcongr; exact Real.exp_one_lt_three.le
         _ < _ := by norm_num
  · apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<10)).2
    rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    calc _ < (5/2:ℝ)^3 := by norm_num
         _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]

private theorem cand_one : (fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) 1=12 := by
  have f : ⌊Real.log 10⌋₊=2 := (Nat.floor_eq_iff <| by linarith [log_ten_interval.1]).mpr
    ⟨log_ten_interval.1.le,by norm_num; exact log_ten_interval.2⟩
  norm_num [f]

private theorem ten_root {u n : ℕ} (hu : 0<u) (hn : 0<n)
    (lower : 12^n≤10^n*u) (upper : 10^n*u<13^n) :
    12≤10*Real.exp (Real.log (u:ℝ)/n) ∧ 10*Real.exp (Real.log (u:ℝ)/n)<13 := by
  have hn' : (n:ℝ)≠0 := by positivity
  have eqn : (10*Real.exp (Real.log (u:ℝ)/n))^n = (10:ℝ)^n*u := by
    rw [mul_pow,←Real.exp_nat_mul,show (n:ℝ)*(Real.log (u:ℝ)/n)=Real.log u by field_simp,
      Real.exp_log (by positivity)]
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ)≤12) (by positivity) hn.ne').mp
    rw [eqn]; exact_mod_cast lower
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ)≤13) hn.ne').mp
    rw [eqn]; exact_mod_cast upper

private theorem separated {n : ℕ} (sep : (∀ n : ℕ, 2≤n → ∀ j : ℤ,
  9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10-(j:ℝ)|)) (hn : 2≤n) {v : ℝ}
    (hv : 0≤v) (hv' : v≤(n:ℝ)*Real.log 10) :
    ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n:ℝ) ≤ (10:ℝ)^n*Real.exp (Real.log ((10:ℝ)^n+v)/((10:ℝ)^n+v)) ∧
    (10:ℝ)^n*Real.exp (Real.log ((10:ℝ)^n+v)/((10:ℝ)^n+v)) < ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n:ℝ)+1 := by
  let L:=(n:ℝ)*Real.log 10
  let t:=(10:ℝ)^n
  let b:=⌊L⌋₊
  have tp : 0<t := by dsimp [t]; positivity
  have lp : 0≤L := hv.trans hv'
  have floorL : (b:ℝ)≤L := Nat.floor_le lp
  have ceilL : L<(b:ℝ)+1 := Nat.lt_floor_add_one L
  have ht : 10≤t := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (show 1≤n by omega))
  have logt : Real.log t=L := Real.log_pow ..
  have bb:=root_bounds (t:=t) (b:=v) ht hv (by simpa only [logt] using hv')
  rw [logt] at bb
  have sq : L^2/t ≤ 9*(n:ℝ)^2/t := by
    apply div_le_div_of_nonneg_right _ tp.le
    have L3 : L≤3*n := by
      dsimp [L]; nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity) (sub_nonneg.mpr log_ten_interval.2.le)]
    nlinarith [mul_nonneg (sub_nonneg.mpr L3) (show 0≤3*(n:ℝ)+L by positivity)]
  have lo:=sep n hn (b:ℤ)
  change 9*(n:ℝ)^2/t < |L-((b:ℤ):ℝ)| at lo
  push_cast at lo
  rw [abs_of_nonneg (sub_nonneg.mpr floorL)] at lo
  have hi:=sep n hn ((b:ℤ)+1)
  change 9*(n:ℝ)^2/t < |L-(((b:ℤ)+1:ℤ):ℝ)| at hi
  push_cast at hi
  rw [abs_of_neg (sub_neg.mpr ceilL)] at hi
  have c : ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n:ℝ)=t+b := by simp [t,b,L]
  change ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n:ℝ)≤t*Real.exp (Real.log (t+v)/(t+v)) ∧ t*Real.exp (Real.log (t+v)/(t+v))<((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n:ℝ)+1
  rw [c]
  exact ⟨by linarith [bb.1],by linarith [bb.2]⟩

theorem root_hits (sep : (∀ n : ℕ, 2≤n → ∀ j : ℤ,
  9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10-(j:ℝ)|)) (n : ℕ) :
    ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n:ℝ) ≤ (10:ℝ)^n*Real.exp (Real.log ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n)/((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n)) ∧
    (10:ℝ)^n*Real.exp (Real.log ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n)/((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n)) < ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n:ℝ)+1 := by
  match n with
  | 0 => norm_num
  | 1 => rw [cand_one]; norm_num only [Nat.cast_ofNat,pow_one]
         exact_mod_cast ten_root (u:=12) (n:=12) (by decide) (by decide) (by decide) (by decide)
  | n+2 =>
    let L:=((n+2:ℕ):ℝ)*Real.log 10
    let b:=⌊L⌋₊
    have lp : 0≤L := by dsimp [L]; positivity
    have c : (10:ℝ)^(n+2)+(b:ℝ)=((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) (n+2):ℝ) := by simp [b,L]
    simpa only [c] using separated (n:=n+2) sep (by omega) (v:=(b:ℝ)) (by positivity) (Nat.floor_le lp)

theorem outer_floor (sep : (∀ n : ℕ, 2≤n → ∀ j : ℤ,
  9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10-(j:ℝ)|)) (n : ℕ) :
    (fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n=⌊(10:ℝ)^((n:ℝ)/(10:ℝ)^n)*(10:ℝ)^n⌋₊ := by
  apply Eq.symm
  apply (Nat.floor_eq_iff (by positivity)).mpr
  rw [Real.rpow_def_of_pos (by norm_num),mul_comm (Real.exp _)]
  match n with
  | 0 => norm_num
  | 1 =>
    rw [cand_one]; norm_num only [Nat.cast_ofNat,pow_one,one_div]
    convert ten_root (u:=10) (n:=10) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [div_eq_mul_inv]
  | n+2 =>
    have h:=separated (n:=n+2) sep (by omega) (v:=0) (by norm_num) (by positivity)
    simp only [add_zero, Real.log_pow] at h
    convert h using 1 <;> ring_nf


open OMA.S_oeis_a334168





theorem block_length {m n : ℕ} (h : (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) m n) :
    (Nat.digits 10 m).length = n+1 := by
  have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) m).2 h.1
  have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) m).2 h.2
  omega

theorem source_iff {m n : ℕ} (h : (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) m n) : P m ↔ (fun m n : ℕ =>
  (m:ℝ) ≤ (10:ℝ)^n * Real.exp (Real.log m/m) ∧
  (10:ℝ)^n * Real.exp (Real.log m/m) < (m:ℝ)+1) m n := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity : 0 < 10^n) h.1
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have ep : Real.exp (Real.log m / m) ^ m = (m:ℝ) := by
    rw [← Real.exp_nat_mul, show (m:ℝ)*(Real.log m/m)=Real.log m by field_simp, Real.exp_log hmr]
  have power : ((10:ℝ)^n * Real.exp (Real.log m/m))^m = (m:ℝ)*((10:ℝ)^n)^m := by
    rw [mul_pow, ep, mul_comm]
  unfold P
  dsimp only
  rw [block_length h, Nat.add_sub_cancel]
  rw [← pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ m) (by positivity) hm.ne',
    ← pow_lt_pow_iff_left₀ (by positivity) (by positivity : (0:ℝ) ≤ m+1) hm.ne',power]
  exact_mod_cast Iff.rfl

theorem hit_unique {x y n : ℕ} (hx : (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) x n) (hy : (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) y n)
    (hitx : (fun m n : ℕ =>
  (m:ℝ) ≤ (10:ℝ)^n * Real.exp (Real.log m/m) ∧
  (10:ℝ)^n * Real.exp (Real.log m/m) < (m:ℝ)+1) x n) (hity : (fun m n : ℕ =>
  (m:ℝ) ≤ (10:ℝ)^n * Real.exp (Real.log m/m) ∧
  (10:ℝ)^n * Real.exp (Real.log m/m) < (m:ℝ)+1) y n) : x = y := by
  have shared : ∀ a b : ℕ, (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) a n → (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) b n → (fun m n : ℕ =>
  (m:ℝ) ≤ (10:ℝ)^n * Real.exp (Real.log m/m) ∧
  (10:ℝ)^n * Real.exp (Real.log m/m) < (m:ℝ)+1) a n → (fun m n : ℕ =>
  (m:ℝ) ≤ (10:ℝ)^n * Real.exp (Real.log m/m) ∧
  (10:ℝ)^n * Real.exp (Real.log m/m) < (m:ℝ)+1) b n → ¬ a < b := by
    intro a b ha hb fa fb hab
    by_cases hn : n = 0
    · subst n
      have ha' := (source_iff ha).2 fa
      have hb' := (source_iff hb).2 fb
      have small : ∀ m : ℕ, (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) m 0 → P m → m = 1 := by
        intro m h hp
        have lm := h.1
        have um := h.2
        norm_num at lm um
        interval_cases m <;> first | rfl | exact absurd hp (by unfold P; decide)
      exact (Nat.ne_of_lt hab) ((small a ha ha').trans (small b hb hb').symm)
    · have ht : 10 ≤ (10:ℕ)^n := by
        simpa using Nat.pow_le_pow_right (by decide : 0<10) (show 1≤n by omega)
      have ra : (10:ℝ) ≤ a := by exact_mod_cast ht.trans ha.1
      have rb : (10:ℝ) ≤ b := by exact_mod_cast ht.trans hb.1
      have ab : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
      have hlog := log_div_antitone ra rb (by linarith : (a:ℝ)≤b)
      have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (by positivity : 0 ≤ (10:ℝ)^n)
      exact False.elim ((not_lt_of_ge (fb.1.trans hm)) (fa.2.trans_le ab))
  exact le_antisymm (Nat.le_of_not_gt (shared y x hy hx hity hitx))
    (Nat.le_of_not_gt (shared x y hx hy hitx hity))



open OMA.S_oeis_a334168

theorem enumeration (f : ℕ → ℕ) (width : ∀ n, (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) (f n) n) (hf : ∀ n, (fun m n : ℕ =>
  (m:ℝ) ≤ (10:ℝ)^n * Real.exp (Real.log m/m) ∧
  (10:ℝ)^n * Real.exp (Real.log m/m) < (m:ℝ)+1) (f n) n) :
    ∀ n, Nat.nth P n = f n := by
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun n =>
    (width n).2.trans_le (width (n+1)).1
  have value : ∀ n, P (f n) := fun n => (source_iff (width n)).2 (hf n)
  have infinite : (Set.ofPred P).Infinite :=
    (Set.infinite_range_of_injective mono.injective).mono (by rintro _ ⟨i,rfl⟩; exact value i)
  have eligible : ∀ i : ℕ, ∀ hfin : (Set.ofPred P).Finite, i < hfin.toFinset.card :=
    fun _ hfin => (infinite hfin).elim
  apply fun n => Eq.symm (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=P) f ?_ (fun i _ => value i)
    (mono.strictMonoOn _) (eligible n))
  intro m hp
  have pm : P m := hp
  have mpos : m ≠ 0 := by
    rintro rfl
    exact absurd pm (by unfold P; decide)
  let n := (Nat.digits 10 m).length - 1
  have hlength : 0 < (Nat.digits 10 m).length := by
    have p := (Nat.lt_digits_length_iff (k:=0) (by decide : 1 < 10) m).2
    apply p
    simp; omega
  have lens : n + 1 = (Nat.digits 10 m).length := by dsimp [n]; omega
  have hm : (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) m n := by
    refine ⟨?_,?_⟩
    · apply (Nat.lt_digits_length_iff (by decide : 1 < 10) m).1
      omega
    · rw [lens]; exact Nat.lt_base_pow_length_digits (by decide)
  exact ⟨n, eligible n, hit_unique (width n) hm (hf n) ((source_iff hm).1 pm)⟩



open OMA.S_oeis_a334168

theorem cand_width (n : ℕ) : (fun m n : ℕ => 10^n ≤ m ∧ m < 10^(n+1)) ((fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) n) n := by
  have bound : Real.log ((10:ℝ)^n) < (10:ℝ)^n := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (10:ℝ)^n)]
  rw [Real.log_pow] at bound
  have f : ⌊(n:ℝ)*Real.log 10⌋₊ < (10:ℕ)^n := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (n:ℝ)*Real.log 10)).mpr
    exact_mod_cast bound
  dsimp only
  rw [pow_succ]
  omega

theorem solution_of_sep (sep : (∀ n : ℕ, 2≤n → ∀ j : ℤ,
  9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10-(j:ℝ)|)) : type_of% @OMA.S_oeis_a334168.main := by
  have eqn := enumeration (fun n : ℕ => 10^n+⌊(n:ℝ)*Real.log 10⌋₊) cand_width (root_hits sep)
  constructor
  · intro n hn
    exact eqn (n-1) |>.trans (by
      rw [Nat.cast_sub hn]
      norm_num)
  · intro n
    simpa [a] using (eqn n).trans (outer_floor sep n)


open Real





private theorem log_large {x : ℝ} (hx : 10^9≤x) : 6000000*Real.log (4*x)<x := by
  have xp : 0<x := by linarith
  have hbase : Real.log (4*10^9)<30 := by
    have h:=Real.log_lt_log (by norm_num : (0:ℝ)<4*10^9) (by norm_num : (4*10^9:ℝ)<10^10)
    rw [Real.log_pow] at h
    norm_num at h ⊢
    linarith [log_ten_interval.2]
  have split : 4*x=(4*(10:ℝ)^9)*(x/10^9) := by ring
  rw [split,Real.log_mul (by norm_num) (by positivity)]
  have u:= Real.log_le_sub_one_of_pos (show 0<x/10^9 by positivity)
  norm_num at u hx hbase ⊢
  linarith

private theorem exp_margin {n : ℕ} (hn : 10^9≤n) :
    9*(n:ℝ)^2/(10:ℝ)^n < (n:ℝ)*Real.exp (-(n:ℝ)) := by
  have hR : (10:ℝ)^9≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  have lpos : 0≤Real.log (4*(n:ℝ)) := Real.log_nonneg (by linarith)
  have l9 : Real.log (9*(n:ℝ)) < n := by
    have h:=Real.log_le_log (show 0<9*(n:ℝ) by positivity)
      (show 9*(n:ℝ)≤(4*(n:ℝ))^2 by nlinarith [sq_nonneg ((n:ℝ)-1)])
    rw [Real.log_pow] at h
    norm_num at h
    linarith [log_large hR]
  have e : Real.log (9*(n:ℝ)) + n < (n:ℝ)*Real.log 10 := by
    nlinarith [mul_pos np (sub_pos.mpr log_ten_interval.1)]
  have v := Real.exp_lt_exp.mpr e
  rw [Real.exp_add,Real.exp_log (by positivity),Real.exp_nat_mul,Real.exp_log (by norm_num)] at v
  rw [Real.exp_neg,lt_mul_inv_iff₀ (Real.exp_pos _),div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left v np]

theorem large_of_gap (gap : (∀ n : ℕ, 10^9≤n → ∀ j : ℤ, |(j:ℝ)|≤4*(n:ℝ) →
  Real.exp (-(n:ℝ)) ≤ |Real.log 10-(j:ℝ)/(n:ℝ)|)) : (∀ n : ℕ, 10^9≤n → ∀ j : ℤ,
  9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10-(j:ℝ)|) := by
  intro n hn j
  have hR : (10:ℝ)^9≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  have margin:=exp_margin hn
  by_cases h : |(j:ℝ)|≤4*n
  · have big:=gap n hn j h
    have absEq : |(n:ℝ)*Real.log 10-(j:ℝ)| = n*|Real.log 10-(j:ℝ)/(n:ℝ)| := by
      calc _ = |(n:ℝ)*(Real.log 10-(j:ℝ)/(n:ℝ))| := by congr 1; field_simp
           _ = _ := by rw [abs_mul,abs_of_pos np]
    rw [absEq]
    exact margin.trans_le (mul_le_mul_of_nonneg_left big np.le)
  · have m : 9*(n:ℝ)^2/(10:ℝ)^n < n := by
      apply margin.trans_le
      have he : Real.exp (-(n:ℝ))≤1 := Real.exp_le_one_iff.mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_left he np.le
    have hsmall : (n:ℝ)*Real.log 10 < 3*n := by
      nlinarith [mul_pos np (sub_pos.mpr log_ten_interval.2)]
    have hpos : 0≤(n:ℝ)*Real.log 10 := by positivity
    rcases (le_total 0 (j:ℝ)) with pos|neg
    · rw [abs_of_nonneg pos] at h
      rw [abs_of_neg (by linarith : (n:ℝ)*Real.log 10-(j:ℝ)<0)]
      linarith
    · rw [abs_of_nonpos neg] at h
      rw [abs_of_nonneg (by linarith : 0≤(n:ℝ)*Real.log 10-(j:ℝ))]
      linarith
end RootDigits

namespace OMA.R_oeis_a334168_R1

def H1 : Prop := ∀ n : ℕ, 10^9 ≤ n → ∀ j : ℤ, |(j:ℝ)| ≤ 4*(n:ℝ) →
  Real.exp (-(n:ℝ)) ≤ |Real.log 10 - (j:ℝ)/(n:ℝ)|

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n < 10^9 → ∀ j : ℤ,
  9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10 - (j:ℝ)|

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334168.main := by
  intro gap finite
  apply RootDigits.solution_of_sep
  intro n hn j
  by_cases h : n < 10^9
  · exact finite n hn h j
  · exact RootDigits.large_of_gap gap n (by omega) j

end OMA.R_oeis_a334168_R1

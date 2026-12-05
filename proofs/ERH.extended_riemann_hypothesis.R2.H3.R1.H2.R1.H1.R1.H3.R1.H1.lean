import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1

/-! Independent construction of the dense Behrend set. -/

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.

Modified from the proof first merged for this step: the separate digit lemma is replaced by
an inline argument (one summed identity over the integers), which shortens the file.
-/

open Finset Behrend

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro G H _ _ φ c g n M L hL h
  obtain ⟨k, hk⟩ := exists_large_sphere n M
  have := pow_injOn_Iio_orderOf.comp map_injOn fun _ k ↦ h.trans' (finFunctionFinEquiv (⟨_, k ·⟩)).2
  use image (c * g ^ map (L * M) ·) (sphere n M k)
  rw [card_image_iff.2 fun _ a _ b _ ↦ this.mono (fun v k ↦ show ∀ i, _ from fun i ↦ ?_)
    a b ?_] <;> simp_all
    [← map_pow, sphere, Behrend.box, -map_apply, ↓forall_mem_image] <;> try nlinarith [k.1 i]
  intro i j _ o _ u hu x v hv y w hw z H
  obtain ⟨a, ha, rfl⟩ := lt_iff_exists_add.1 o
  have e := @this ((i + a) • v) (by simp; nlinarith [hv ·]) (i • w + a • u)
    (by simp; nlinarith [hu ·, hw ‹_›]) (by simpa [pow_add, pow_mul', ↓div_pow,
    div_eq_iff_eq_mul, ← mul_assoc, -map_apply, -nsmul_eq_mul] using H)
  -- Equal radii force `v = u`: summing the identity below over the digits gives
  -- `(i + a) * a * ∑ l, (u l - v l) ^ 2 = 0`, and every summand is nonnegative.
  zify at x y z
  have s : ∑ l, (i + a) * a * (u l - v l : ℤ) ^ 2 = 0 := by
    rw [sum_congr rfl fun l _ ↦
      show _ = i * (i * (w l : ℤ) ^ 2 + a * u l ^ 2 - (i + a) * v l ^ 2) by
        linear_combination ((i + a) * v l - a * u l + i * w l : ℤ) *
          (mod_cast congrFun e l : ((i + a) * v l : ℤ) = i * w l + a * u l)]
    simp [← mul_sum, sum_add_distrib, sum_sub_distrib, x, y, z, ← add_mul]
  simp [funext fun l ↦ show v l = u l by
    have := (sum_eq_zero_iff_of_nonneg fun l _ ↦ by positivity).1 s l (mem_univ l)
    simp [ha.ne', sub_eq_zero] at this; lia]

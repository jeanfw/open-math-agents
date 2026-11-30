import OMAStatements.S_mo_376096

namespace OMA.W376096

open Filter Topology

noncomputable def FR (k m j : ℕ) : ℝ := ((j + k + 1).choose k : ℝ) * (1 / ((m : ℝ) + 2)) ^ (j + k + 2)

noncomputable def u (k m : ℕ) : ℝ := (1 / ((m : ℝ) + 1)) ^ (k + 1)

lemma inner (k m : ℕ) : HasSum (fun j : ℕ => FR k m j) (u k m - u k (m + 1)) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr : ‖(1 / ((m : ℝ) + 2))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_lt_one (by positivity)]; linarith
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k hr
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have h2 := h1.mul_left ((1 / ((m : ℝ) + 2)) ^ (k + 1))
  have hf : ∀ j : ℕ, FR k m j = (1 / ((m : ℝ) + 2)) ^ (k + 1) *
      (((j + 1 + k).choose k : ℝ) * (1 / ((m : ℝ) + 2)) ^ (j + 1)) := by
    intro j
    unfold FR
    rw [show j + k + 1 = j + 1 + k by ring]
    ring
  have hv : u k m - u k (m + 1) = (1 / ((m : ℝ) + 2)) ^ (k + 1) *
      (1 / (1 - 1 / ((m : ℝ) + 2)) ^ (k + 1) -
        ∑ i ∈ Finset.range 1, ((i + k).choose k : ℝ) * (1 / ((m : ℝ) + 2)) ^ i) := by
    unfold u
    simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, zero_add]
    have e : (1 / ((m : ℝ) + 2)) ^ (k + 1) * (1 / (1 - 1 / ((m : ℝ) + 2)) ^ (k + 1))
        = (1 / ((m : ℝ) + 1)) ^ (k + 1) := by
      rw [← one_div_pow, ← mul_pow]
      congr 1
      have hne : (m : ℝ) + 2 ≠ 0 := by positivity
      have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (1 : ℝ) - 1 / ((m : ℝ) + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
        rw [eq_div_iff hne]; field_simp; ring
      rw [h3]; field_simp
    rw [mul_sub, e, mul_one]
    push_cast
    ring_nf
  simp only [hf, hv]
  exact h2

lemma outer (k : ℕ) : HasSum (fun m : ℕ => u k m - u k (m + 1)) 1 := by
  have hanti : ∀ m, u k (m + 1) ≤ u k m := by
    intro m
    unfold u
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => sub_nonneg.mpr (hanti m))]
  have hs : ∀ n, ∑ i ∈ Finset.range n, (u k i - u k (i + 1)) = u k 0 - u k n := by
    intro n; exact Finset.sum_range_sub' (u k) n
  simp only [hs]
  have h0 : u k 0 = 1 := by simp [u]
  have ht : Tendsto (fun n : ℕ => u k n) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (k + 1)
    simpa [u] using this
  have := (tendsto_const_nhds (x := u k 0)).sub ht
  simpa [h0] using this

lemma FR_nonneg (k m j : ℕ) : 0 ≤ FR k m j := by
  unfold FR; positivity

lemma summ (k : ℕ) : Summable (fun p : ℕ × ℕ => FR k p.1 p.2) := by
  rw [summable_prod_of_nonneg (fun p => FR_nonneg k p.1 p.2)]
  refine ⟨fun m => (inner k m).summable, ?_⟩
  have : (fun m : ℕ => ∑' j, FR k m j) = fun m => u k m - u k (m + 1) := by
    funext m; exact (inner k m).tsum_eq
  simp only [this]
  exact (outer k).summable

lemma real_total (k : ℕ) : ∑' j : ℕ, ∑' m : ℕ, FR k m j = 1 := by
  have hc := Summable.tsum_comm (f := fun m j => FR k m j) (summ k)
  rw [hc]
  have : (fun m : ℕ => ∑' j, FR k m j) = fun m => u k m - u k (m + 1) := by
    funext m; exact (inner k m).tsum_eq
  simp only [this]
  exact (outer k).tsum_eq

lemma zeta_sub (n : ℕ) (hn : 1 < n) :
    HasSum (fun m : ℕ => 1 / (((m + 2 : ℕ) : ℂ)) ^ n) (riemannZeta n - 1) := by
  have hs : Summable (fun m : ℕ => 1 / ((m : ℂ)) ^ n) := by
    have := (Real.summable_one_div_nat_pow (p := n)).mpr hn
    refine Summable.of_norm ?_
    simpa using this
  have h := hs.hasSum
  rw [← zeta_nat_eq_tsum_of_gt_one hn] at h
  have h2 := (hasSum_nat_add_iff' 2).mpr h
  have hn0 : n ≠ 0 := by omega
  simpa [Finset.sum_range_succ, hn0] using h2

lemma term (k j : ℕ) :
    ((j + k + 1).choose k : ℂ) * (riemannZeta ((j + k + 2 : ℕ) : ℂ) - 1)
      = ((∑' m : ℕ, FR k m j : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  symm
  apply HasSum.tsum_eq
  have h := (zeta_sub (j + k + 2) (by omega)).mul_left ((j + k + 1).choose k : ℂ)
  have hf : ∀ m : ℕ, ((FR k m j : ℝ) : ℂ) = ((j + k + 1).choose k : ℂ) *
      (1 / (((m + 2 : ℕ) : ℂ)) ^ (j + k + 2)) := by
    intro m
    unfold FR
    push_cast
    simp
  simp only [hf]
  exact h

end OMA.W376096

theorem OMA.solution : type_of% @OMA.S_mo_376096.main := by
  intro k
  simp only [OMA.W376096.term]
  rw [← Complex.ofReal_tsum, OMA.W376096.real_total]
  simp

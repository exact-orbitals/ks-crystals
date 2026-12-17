import ThermalCrystals.WeightedShellPlateau

/-! # Reverse heat on the high-frequency part of the adaptive transfer

The adjoint term in spectral Jensen uses the full Gibbs law even when the
forward column is truncated. At Fourier energy above the count cap K,
half of the thermal exponential pays the entire polynomial shell price.
The remaining reciprocal-lattice heat trace needs only the unweighted
shell probabilities. Their sum is at most five.
-/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary
open WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

/-- The count weight and number of cubes have a uniform polynomial price. -/
theorem weighted_shell_cover_price {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀) (m j : ℕ) :
    let K := weightedShellCap j
    let h := weightedShellSpacing h₀ K m
    K^m * ((labels R h).card : ℝ) ≤ ((2*R+2*h₀)^3*h₀⁻¹^3)*K^(weightedShellDegree m) := by
  intro K h
  have cap := weightedShellCap_one_le j
  have pk : 0 < K := zero_lt_one.trans_le cap
  have hs := weightedShellSpacing_bounds cap hh₀ m
  have degree : ((m:ℝ)+((m:ℝ)+2)*3/2) ≤ weightedShellDegree m := by
    have d : 4*(m:ℝ)+9 ≤ weightedShellDegree m := by exact_mod_cast le_max_left (4*m+9) (5*m+8)
    linarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    _ ≤ K^m * ((2*R+2*h₀)^3*h⁻¹^3) :=
      mul_le_mul_of_nonneg_left (shell_labels_card_le hR hs.1 hs.2) (pow_nonneg pk.le _)
    _ = ((2*R+2*h₀)^3*h₀⁻¹^3)*K^((m:ℝ)+((m:ℝ)+2)*3/2) := by
      rw [weightedShellSpacing_inv_pow pk, Real.rpow_add pk, Real.rpow_natCast]
      ring_nf
    _ ≤ _ := by
      rw [← Real.rpow_natCast K (weightedShellDegree m)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le cap degree) (by positivity)

/-- Half the high-energy damping pays any fixed polynomial in the cap. -/
theorem shell_price_heat_damping {β : ℝ} (hβ : 0 < β) (d : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ {K E : ℝ}, 0 ≤ K → K ≤ E →
      K^d * Real.exp (-β*E/4) ≤ A * Real.exp (-(β/2)*E/4) := by
  let b := β/8
  have hb : 0 < b := by dsimp [b]; positivity
  let A := (d.factorial:ℝ)/b^d
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro K E hK hE
  have nn := hK.trans hE
  have ex := Real.pow_div_factorial_le_exp (b*E) (mul_nonneg hb.le nn) d
  have pf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have pb := pow_pos hb d
  have pd : E^d ≤ A*Real.exp (b*E) := by
    have z := (div_le_iff₀ pf).mp ex
    rw [mul_pow] at z
    dsimp only [A]; field_simp [pb.ne']; nlinarith only [z]
  calc
    _ ≤ (A*Real.exp (b*E))*Real.exp (-β*E/4) :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hK hE d).trans pd) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; dsimp only [b]; congr 2; ring

/-- The untruncated occupation entering the reverse KMS estimate. -/
def GibbsCell.shellProbability {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (χ : C(Cell,ℝ)) (j : ℕ) : ℝ :=
  ∑' t, canonicalGibbs B.levels t * ‖physicalShell (Λ.supercell l hl) (M.q*l^3) χ j (B.fermionKet t)‖^2

theorem GibbsCell.shellProbability_sum {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (χ : C(Cell,ℝ)) (nn : ∀ x, 0 ≤ χ x) (F : Finset ℕ) :
    ∑ j ∈ F, B.shellProbability χ j ≤ 5 := by
  let f := fun j t => canonicalGibbs B.levels t *
    ‖physicalShell (Λ.supercell l hl) (M.q*l^3) χ j (B.fermionKet t)‖^2
  have hp t := (canonicalGibbs_pos B.levels t).le
  have unit (t) : ‖B.fermionKet t‖ = 1 := B.ortho.1 t
  have sm (j) : Summable (f j) := Summable.of_nonneg_of_le (fun t => mul_nonneg (hp t) (sq_nonneg _))
    (fun t => mul_le_of_le_one_right (hp t) (by simpa [unit t] using shell_norm_le χ j (B.fermionKet t)))
    (canonicalGibbs_summable B.levels)
  change ∑ j ∈ F, ∑' t, f j t ≤ _
  rw [← Summable.tsum_finsetSum (fun j _ => sm j)]
  have col t : ∑ j ∈ F, f j t ≤ 5 * canonicalGibbs B.levels t := by
    dsimp only [f]; rw [← Finset.mul_sum, mul_comm 5]
    apply mul_le_mul_of_nonneg_left _ (hp t)
    simpa [unit t] using shell_norm_sum χ nn F (B.fermionKet t)
  have le := Summable.tsum_le_tsum col (summable_sum fun j _ => sm j) ((canonicalGibbs_summable B.levels).mul_left 5)
  simpa [tsum_mul_left,canonicalGibbs_sum_one] using le

/-- Full reverse replacement column averaged over the actual normalized
spin-resolved bank; the count-weighted cube sum precedes the heat factor. -/
def GibbsCell.weightedReverseMode {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (y : Phys) {R h₀ A a : ℝ} (ha : 0 < a) {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : ℝ :=
  let S := Λ.supercell l hl
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  let χ := (physicalCountProfile S y ha).val
  let lam := S.kin 0 e.2
  if K < lam then
    (2/(Real.exp 1*β)*lam*Real.exp (-β*lam/4)) * (K^m * ∑ c ∈ labels R h,
      (((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑' t, canonicalGibbs B.levels t *
        ‖(gatedReplacement S (M.q*l^3) (cutoffPlaneWave S (shellCubeCutoff S (toCell (toCoord S y)) h c) e.1 e.2)
          ((Q.cube j c e.1).g k) χ ⟨shellGate j,(shellGate_smooth j).continuous⟩).adjoint (B.ψ t)‖^2)
  else 0

/-- For every finite set of count shells the weighted high-mode reverse
heat of the actual Gibbs replacements has a volume-uniform bound. -/
theorem weighted_gibbs_high_reverse_heat (Λ : Lattice) {β : ℝ} (hβ : 0 < β) {R h₀ a : ℝ}
    (hR : 0 ≤ R) (hh₀ : 0 < h₀) (ha : 0 < a) (cover : 3*(R+5*h₀) ≤ a) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys)
      (F : Finset ℕ) {A : ℝ} (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m),
      2*a < greenInjectivityRadius (Λ.supercell l hl) →
      (∀ j, Summable (B.weightedReverseMode y ha Q j)) ∧
        ∑ j ∈ F, ∑' e, B.weightedReverseMode y ha Q j e ≤ C := by
  obtain ⟨H,hH,heat⟩ := tagged_reverse_heat_sum Λ (show 0 < β/2 by positivity)
  obtain ⟨D,hD,damping⟩ := shell_price_heat_damping hβ (weightedShellDegree m)
  let V := 2*∫ x, ballCount (0:Phys) a x
  have hV : 0 ≤ V := mul_nonneg (by norm_num) (integral_nonneg fun x => (ballCount_range _ _ _).1)
  let width := (2*R+2*h₀)^3*h₀⁻¹^3
  have hw : 0 ≤ width := by dsimp [width]; positivity
  let c0 := 2/(Real.exp 1*β)
  have hc : 0 ≤ c0 := by dsimp [c0]; positivity
  let C := c0*width*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(C*(2*H*V))*5, by positivity, ?_⟩
  intro M l hl B y F A Q fit
  let S := Λ.supercell l hl
  let χ := (physicalCountProfile S y ha).val
  let W := B.shellProbability χ
  have hW (j) : 0 ≤ W j := tsum_nonneg fun t => mul_nonneg (canonicalGibbs_pos B.levels t).le (sq_nonneg _)
  let Hmode := fun j p => S.kin 0 p * Real.exp (-(β/2)*S.kin 0 p/4) * (V*W j/S.vol)
  have hHm (j p) : 0 ≤ Hmode j p := mul_nonneg (mul_nonneg (kin_nonneg ..) (Real.exp_pos _).le)
    (div_nonneg (mul_nonneg hV (hW j)) (vol_pos S).le)
  have price (j) (e : Fin 2 × (Fin 3 → ℤ)) :
      0 ≤ B.weightedReverseMode y ha Q j e ∧ B.weightedReverseMode y ha Q j e ≤ C*Hmode j e.2 := by
    let K := weightedShellCap j
    let h := weightedShellSpacing h₀ K m
    let lam := S.kin 0 e.2
    have hlam : 0 ≤ lam := kin_nonneg ..
    have hk := weightedShellCap_one_le j
    have pk : 0 < K := zero_lt_one.trans_le hk
    have hs := weightedShellSpacing_bounds hk hh₀ m
    unfold GibbsCell.weightedReverseMode
    dsimp only
    split_ifs with high
    swap
    · exact ⟨le_rfl,mul_nonneg hC (hHm j e.2)⟩
    let row := fun c (k : Fin (8*2^j)) => ∑' t, canonicalGibbs B.levels t *
      ‖(gatedReplacement S (M.q*l^3) (cutoffPlaneWave S (shellCubeCutoff S (toCell (toCoord S y)) h c) e.1 e.2)
        ((Q.cube j c e.1).g k) χ ⟨shellGate j,(shellGate_smooth j).continuous⟩).adjoint (B.ψ t)‖^2
    let rev := ∑ c ∈ labels R h, (((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, row c k
    have hr : 0 ≤ rev := Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => tsum_nonneg fun t => mul_nonneg (canonicalGibbs_pos B.levels t).le (sq_nonneg _))
    change 0 ≤ c0*lam*Real.exp (-β*lam/4)*(K^m*rev) ∧ _ ≤ _
    refine ⟨by positivity, ?_⟩
    have each c (mem : c ∈ labels R h) (k) : row c k ≤ V*W j/S.vol := by
      obtain ⟨sf,sg⟩ := Q.plateau hh₀ ha cover fit j e.1 e.2 k c mem
      have mode := B.heat_column_le _ _ ((Q.cube j c e.1).unit k) χ j sf sg
        (shell_cube_mode_mass S y ha hs.1 hs.2 cover fit mem e.1 e.2)
      exact mode.trans_eq (by change V/S.vol * W j = _; ring)
    have slots : rev ≤ ((labels R h).card:ℝ) * (V*W j/S.vol) := by
      have bd := Finset.sum_le_sum (s := labels R h) fun c hc' => average_le (by positivity) (row c) (each c hc')
      simpa only [Finset.sum_const,nsmul_eq_mul] using bd
    have unit : 0 ≤ V*W j/S.vol := div_nonneg (mul_nonneg hV (hW j)) (vol_pos S).le
    have slotPrice : K^m * rev ≤ width*K^(weightedShellDegree m) * (V*W j/S.vol) := by
      calc _ ≤ K^m * (((labels R h).card:ℝ) * (V*W j/S.vol)) :=
        mul_le_mul_of_nonneg_left slots (pow_nonneg pk.le _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (weighted_shell_cover_price hR hh₀ m j) unit
    have dh := damping pk.le high.le
    calc
      _ ≤ c0*lam*Real.exp (-β*lam/4)*(width*K^(weightedShellDegree m)*(V*W j/S.vol)) :=
        mul_le_mul_of_nonneg_left slotPrice (by positivity)
      _ = (c0*width*lam*(V*W j/S.vol))*(K^(weightedShellDegree m)*Real.exp (-β*lam/4)) := by ring
      _ ≤ (c0*width*lam*(V*W j/S.vol))*(D*Real.exp (-(β/2)*lam/4)) :=
        mul_le_mul_of_nonneg_left dh (by positivity)
      _ = _ := by dsimp only [C,Hmode,lam]; ring
  have single j := heat l hl (V*W j) (mul_nonneg hV (hW j)) (fun _ => V*W j/S.vol)
    (fun _ => div_nonneg (mul_nonneg hV (hW j)) (vol_pos S).le) (fun _ => le_rfl)
  have twice j := fin_two_tsum (Hmode j) (hHm j) (single j).1
  have sm j := Summable.of_nonneg_of_le (fun e => (price j e).1) (fun e => (price j e).2) ((twice j).1.mul_left C)
  refine ⟨sm,?_⟩
  have sumj j : ∑' e, B.weightedReverseMode y ha Q j e ≤ C*(2*H*V)*W j := by
    have le := Summable.tsum_le_tsum (fun e => (price j e).2) (sm j) ((twice j).1.mul_left C)
    rw [tsum_mul_left,(twice j).2] at le
    apply le.trans
    calc _ ≤ C*(2*(H*(V*W j))) := by gcongr; exact (single j).2
         _ = _ := by ring
  have bound := Finset.sum_le_sum (s := F) fun j _ => sumj j
  rw [← Finset.mul_sum] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (B.shellProbability_sum χ (profile_nonneg S y ha fit) F) (by positivity))

end ThermalCrystals.PhysicalBoundary

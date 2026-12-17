import ThermalCrystals.Ground.TwoHoleTailAssemblyYLayer
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders
import ThermalCrystals.Ground.TwoHoleTailPhysicalPaidRung
import ThermalCrystals.Ground.TwoHoleTailPhysicalPackage
import ThermalCrystals.Ground.TwoHoleTailWordInputs

/-! The physical chart data and one extra continuous source. The
source is evaluated on the same column as the energy estimate. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {G : AngularChartDomain F Q (Lp K 2 μ) 3} {Ncol K₂ top m : ℕ}
    {Z ζ κ Zmax ζmax κmax C₁ C₂ Cy Md r t B c : ℝ}

/-- Common constructor for the first and second finite shifts.
The ordinary kernel remains on Cr with the actual moved gate J₂.
The same correction occurs in the identity and in the charge. -/
theorem physical_source_data (Cr C : ConormalChartColumns G.kinetic Ncol)
    (hZ : 0 ≤ Z ∧ Z ≤ Zmax) (hζ : 0 ≤ ζ ∧ ζ ≤ ζmax) (hκ : 0 ≤ κ ∧ κ ≤ κmax)
    (norming : ∀ f : F, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i : Fin 3, ‖(G.dy i f : Lp K 2 μ)‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity) (J₂ : ℕ → F →L[ℂ] F)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hK₂ : 1 ≤ K₂) (hCy : 0 ≤ Cy)
    {χ : ℕ → ℝ → ℝ} {depth : ℕ} (cuts : PhysicalRootCutoffs depth t c χ) (room : top ≤ depth)
    (ht : 0 < t) (tr : t ≤ r) (small : t ≤ 1)
    (s : ℕ → ConormalInteriorStep G) (region : ∀ j ≤ top, (s j).U = ball 0 r)
    (same : ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, (s j).F₀.val x = (A j).full x)
    (form : ∀ j ≤ top, ∀ f : Q, (∑ i : Fin m, ‖((A j).derivative i f : Lp K 2 μ)‖^2) ≤
      B * ‖(J (j+1)).value (G.embed f)‖^2)
    (der : ∀ j ≤ top, ∀ (i : Fin 3) (h : Lp K 2 μ), ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (val : ∀ j ≤ top, ∀ h : Lp K 2 μ, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (Gy : ∀ j, ConormalChartForm F (ConormalInteriorStep.U
      (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) (s j)))
    (jets : ∀ j ≤ top, ∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f h,
      ‖iteratedFDeriv ℝ i (fun y => (Gy j).val y f h) x‖ ≤ Cy * ‖f‖ * ‖h‖)
    (move : ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, ∀ f h,
      (Gy j).val x ((J j).full ((J j).full f)) h = (Gy j).val x ((J j).full f) (J₂ j h))
    (corr : ℕ → List ConormalGenerator → (ProductChartGraph 3 F (Lp K 2 μ) →L⋆[ℂ] ℂ))
    (Yd : ℕ → List ConormalGenerator → ℕ → ℝ → ℝ → ℝ)
    (hy : ∀ j w k a δ, 0 ≤ Yd j w k a δ)
    (pay : ∀ j ≤ top, ∀ (w : List ConormalGenerator) (k : ℕ) (a δ : ℝ), 0 < δ →
      ∀ z : ProductChartGraph 3 F (Lp K 2 μ),
        (⇑z.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖ * χ j ‖x‖)^2 •
          (J j).full ((J j).full (angularTail k (C.column w) x))) →
        ‖corr j w z‖ ≤ Md *
          Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * χ j ‖x‖) •
            (J j).full (angularTail k (C.column w) x)‖^2) * Real.sqrt (Yd j w k a δ))
    (equation : ∀ j ≤ top, ∀ w : List ConormalGenerator, w.length < Ncol →
      ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
        tsupport φ ⊆ (s j).U → ∀ f,
        tagFormRow G.kinetic Z ((s j).F₀.addConstant (s j).openU
          (angularTransverseForm G.kinetic G.dy (vel j).derivative ζ κ)).val (C.column w) φ
            ((J j).full ((J j).full f)) =
          ((conormalWordSources w).map (fun q =>
            C.term (s j).F₀ Z q φ ((J j).full ((J j).full f)))).sum +
          ((ySources w).map (fun q => Cr.term (Gy j) Z q φ ((J j).full ((J j).full f)))).sum +
          corr j w (realChartTensor G.kinetic hs hc ((J j).full ((J j).full f)))) :
    ∃ P : YPadData G Cr C K₂ top Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) Md r B c,
      P.J = J ∧ P.J₂ = J₂ ∧ P.χ = χ ∧ ∀ j w k a δ, P.Yd j w k a δ = Yd j w k a δ := by
  classical
  have ht₀ : (0:Phys) ∈ ball (0:Phys) t := mem_ball_self ht
  have hU (j : ℕ) (hj : j ≤ top) : ball (0:Phys) t ⊆ (s j).U := by
    rw [region j hj]
    exact ball_subset_ball tr
  have nn : 0 ≤ 2 * Cy := mul_nonneg zero_le_two hCy
  have order (k : ℕ) (hk : k ≤ K₂) : max k 1 ≤ K₂ := max_le hk hK₂
  let inc (j k : ℕ) (hk : k ≤ K₂) : AngularChartIncrement F (ball 0 t) k (2 * Cy) :=
    if hj : j ≤ top then
      kernelIncrement (Gy j) isOpen_ball (hU j hj) ht₀ k K₂ (order k hk) hCy le_rfl (jets j hj)
    else zeroIncrement _ k nn
  have inc_eq (j : ℕ) (hj : j ≤ top) (k : ℕ) (hk : k ≤ K₂) :
      inc j k hk = kernelIncrement (Gy j) isOpen_ball (hU j hj) ht₀ k K₂ (order k hk)
        hCy le_rfl (jets j hj) := dif_pos hj
  have contract (f : F) : ‖G.spectator f‖ ≤ ‖f‖ := by
    have hn : 0 ≤ ∑ i : Fin 3, ‖(G.dy i f : Lp K 2 μ)‖^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right hn).trans_eq (norming f).symm)
  let P : YPadData G Cr C K₂ top Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) Md r B c := {
    Z := Z
    ζ := ζ
    κ := κ
    hZ := hZ
    hζ := hζ
    hκ := hκ
    norming := norming
    J := J
    vel := vel
    U j := (s j).U
    O _ := ball 0 t
    radius := cuts.radius
    χ := χ
    m _ _ := m
    σ _ _ := 0
    A j _ hk := ((A j).mono (ball_subset_ball tr)).toOrder hk
    F₀ j := (s j).F₀
    Gy := Gy
    frozen j := (Gy j).val 0
    S := inc
    P _ k _ := zeroIncrement _ k nn
    J₂ := J₂
    openU j := (s j).openU
    geom j hj := by
      rw [region j hj]
      exact ⟨isOpen_ball, convex_ball .., ball_subset_ball tr,
        fun _ hx => (mem_ball_zero_iff.mp hx).le, cuts.nonneg j, (cuts.inside j (hj.trans room)).le.trans tr,
        closedBall_subset_ball (cuts.inside j (hj.trans room))⟩
    σ_le _ _ _ _ := ⟨le_rfl, le_rfl⟩
    same j hj _ _ := same j hj
    jets j hj := (A j).form_jets_of_chart h₁ h₂ contract isOpen_ball (ball_subset_ball tr)
      (s j).F₀ (same j hj)
    comm j hj := (A j).form_comm_of_chart (ball_subset_ball tr) (s j).F₀ (same j hj)
    gjets j hj := kernel_gjets (Gy j) le_rfl (jets j hj)
    hfr j hj := kernel_hfr (Gy j) ht₀ hCy le_rfl (jets j hj)
    split j hj k hk x _ := by
      rw [inc_eq j hj k hk]
      exact kernel_split (Gy j) isOpen_ball (hU j hj) ht₀ k K₂ (order k hk) hCy le_rfl
        (jets j hj) nn x
    hJ₂ j hj := kernel_frozen_move (Gy j) ht₀ (J j).full (J₂ j) (move j hj)
    hJ₂' j hj k hk := by
      rw [inc_eq j hj k hk]
      exact kernel_increment_move (Gy j) isOpen_ball (hU j hj) ht₀ k K₂ (order k hk)
        hCy le_rfl (jets j hj) nn (J j).full (J₂ j) (move j hj)
    smooth j _ := cuts.smooth j
    compact j _ := cuts.compact j
    vanish j _ := cuts.vanish j
    diff j _ := cuts.diff j
    meas j _ := cuts.meas j
    nonneg j _ := cuts.pos j
    supp j hj a ha :=
      (le_of_not_gt (fun h => ha (cuts.vanish j a h))).trans ((cuts.inside j (hj.trans room)).le.trans small)
    nest j _ := cuts.nest j
    cut_der j hj := cuts.derivative j (hj.trans room)
    dom_form j hj _ _ := form j hj
    dom_der := der
    dom_val := val
    corr := corr
    Yd := Yd
    Yd_nonneg := hy
    corr_bound j hj w k a δ hδ _ z _ hz := pay j hj w k a δ hδ z hz
    row := equation
  }
  exact ⟨P, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩

end ThermalCrystals.Ground.ColumnEngine

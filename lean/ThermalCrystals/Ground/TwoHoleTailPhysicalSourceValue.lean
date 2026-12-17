import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleSourceRow

/-! All three y-source pairs depend only on the value of a supported
test. Keep the j-kernel on Ci in the ordinary y slot and put the
remaining five actions in the single correction slot. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ} {U : Set Phys}

def PhysicalValueAction (U : Set Phys) (L : ProductChartGraph 3 F H →L⋆[ℂ] ℂ) : Prop :=
  ∀ p q : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x ∉ U → p.1 x = 0) → p.1 = q.1 → L p = L q

variable {C : ConormalChartColumns E N} {G : ConormalChartForm F U}
    {B : F →L⋆[ℂ] F →L[ℂ] ℂ} {Z : ℝ} {word : List ConormalGenerator}
    {L D : ProductChartGraph 3 F H →L⋆[ℂ] ℂ}

theorem PhysicalSourceRead.values (read : PhysicalSourceRead C G B Z word L D) :
    PhysicalValueAction U L ∧ PhysicalValueAction U D := by
  constructor
  · intro p q off same
    have off' : ∀ᵐ x ∂μ, x ∉ U → q.1 x = 0 := by rw [← same]; exact off
    rw [read.1 p off, read.1 q off']
    refine congrArg List.sum (List.map_congr_left ?_)
    intro s hs
    obtain ⟨_, v, kind, _⟩ := ySources_shape word s hs
    simp only [ConormalChartColumns.graphTerm, kind, same]
  · intro p q off same
    have off' : ∀ᵐ x ∂μ, x ∉ U → q.1 x = 0 := by rw [← same]; exact off
    rw [read.2 p off, read.2 q off', same]

theorem PhysicalSourceRead.tensor (read : PhysicalSourceRead C G B Z word L D)
    {R : ℝ} (ho : IsOpen U) (ball : ∀ x ∈ U, ‖x‖ ≤ R) (legal : word.length < N)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hu : tsupport φ ⊆ U) (a : F) :
    L (realChartTensor E hs hc a) = ((ySources word).map (fun s => C.term G Z s φ a)).sum := by
  obtain ⟨L', graph, tensor⟩ := ySource_graph C ho ball G Z word legal
  let p := realChartTensor E hs hc a
  have off : ∀ᵐ x ∂μ, x ∉ U → p.1 x = 0 :=
    (realChartTensor_spec E hs hc a).1.mono fun x hx outside => by
      rw [show p.1 x = φ x • a from hx,
        image_eq_zero_of_notMem_tsupport (fun mem => outside (hu mem)), zero_smul]
  exact (read.1 p off).trans ((graph p off).symm.trans (tensor φ hs hc hu a))

/-- Extract the separated y-source required by YPadData without
changing the sign or the leading term of the mixed coefficient. -/
theorem physical_source_correction
    {Ci Cj Cr : ConormalChartColumns E N} {Gi Gj Ghat : ConormalChartForm F U}
    {Bi Bj Bij : F →L⋆[ℂ] F →L[ℂ] ℂ}
    {Lj Dj Li Di Lij Dij : ProductChartGraph 3 F H →L⋆[ℂ] ℂ}
    (rj : PhysicalSourceRead Ci Gj Bj Z word Lj Dj)
    (ri : PhysicalSourceRead Cj Gi Bi Z word Li Di)
    (rij : PhysicalSourceRead Cr Ghat Bij Z word Lij Dij)
    {R : ℝ} (ho : IsOpen U) (ball : ∀ x ∈ U, ‖x‖ ≤ R) (legal : word.length < N) :
    let corr := Dj + (Li+Di) - (Lij+Dij)
    PhysicalValueAction U corr ∧
      ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ U → ∀ a,
        ((Lj+Dj) + (Li+Di) - (Lij+Dij)) (realChartTensor E hs hc a) =
          ((ySources word).map (fun s => Ci.term Gj Z s φ a)).sum +
          corr (realChartTensor E hs hc a) := by
  intro corr
  constructor
  · intro p q off same
    simp only [corr, sub_apply, add_apply, rj.values.2 p q off same,
      ri.values.1 p q off same, ri.values.2 p q off same,
      rij.values.1 p q off same, rij.values.2 p q off same]
  · intro φ hs hc hu a
    rw [← rj.tensor ho ball legal φ hs hc hu a]
    simp only [corr, sub_apply, add_apply]
    abel

theorem physical_source_correction_bound
    (Dj Li Di Lij Dij : ProductChartGraph 3 F H →L⋆[ℂ] ℂ) (t : ProductChartGraph 3 F H)
    {M M₂ Md ζmax X Y : ℝ}
    (dj : ‖Dj t‖ ≤ Md * Real.sqrt X * Real.sqrt Y)
    (hi : ‖Li t‖ ≤ M * Real.sqrt X * Real.sqrt Y)
    (di : ‖Di t‖ ≤ Md * Real.sqrt X * Real.sqrt Y)
    (hij : ‖Lij t‖ ≤ M₂ * Real.sqrt X * Real.sqrt Y)
    (dij : ‖Dij t‖ ≤ 32 * ζmax * Real.sqrt X * Real.sqrt Y) :
    ‖(Dj + (Li+Di) - (Lij+Dij)) t‖ ≤
      (M + 2*Md + M₂ + 32*ζmax) * Real.sqrt X * Real.sqrt Y := by
  have bi := (norm_add_le (Li t) (Di t)).trans (add_le_add hi di)
  have bij := (norm_add_le (Lij t) (Dij t)).trans (add_le_add hij dij)
  simp only [sub_apply, add_apply]
  exact ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add dj bi)) bij)).trans_eq (by ring)

end ThermalCrystals.Ground.ColumnEngine

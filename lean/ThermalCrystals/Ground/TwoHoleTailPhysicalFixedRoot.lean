import ThermalCrystals.Ground.PhysicalConormalCommonCore
import ThermalCrystals.Ground.TwoHoleTailPhysicalCropRows

/-! Identify the fixed tower with the actual native input by its kinetic
readout and nest the narrower physical tests inside every outer crop. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- After the first k crops, the unused kth step still has its native
row. Each earlier crop is a plateau for that step. -/
theorem physical_unused_row {F A H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : AngularChartDomain F A H 3} (s : ℕ → ConormalInteriorStep G)
    (nest : ∀ i j, i < j → (s i).Nested (s j)) (w : Lp F 2 μ) (k : ℕ)
    (row : (s k).Row w) :
    (s k).Row ((List.range k).foldl (fun f i => (s i).crop f) w) := by
  have step (idx : List ℕ) (bnd : ∀ i ∈ idx, i < k) (u : Lp F 2 μ) (hu : (s k).Row u) :
      (s k).Row (idx.foldl (fun f i => (s i).crop f) u) := by
    induction idx generalizing u with
    | nil => exact hu
    | cons i tail ih =>
      exact ih (fun j hj => bnd j (List.mem_cons.mpr (Or.inr hj))) ((s i).crop u)
        (ConormalInteriorStep.row_crop (nest i k (bnd i (List.mem_cons.mpr (Or.inl rfl)))) u hu)
  exact step (List.range k) (fun i hi => List.mem_range.mp hi) w row

private theorem equal_of_kinetic_read {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (L : V →L[ℂ] Lp K 2 μ) (inj : Function.Injective L)
    (w v : Lp V 2 μ) (u : Phys × Phys → K)
    (hw : ∀ᵐ x ∂μ, ⇑(L (w x)) =ᵐ[μ] fun y => u (x,y))
    (hv : ∀ᵐ x ∂μ, ⇑(L (v x)) =ᵐ[μ] fun y => u (x,y)) : w = v := by
  apply Lp.ext
  filter_upwards [hw, hv] with x hx hy
  exact inj (Lp.ext (hx.trans hy.symm))

private theorem native_rows_of_read {F A : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    (G : AngularChartDomain F A (Lp K 2 μ) 3) (s : ℕ → ConormalInteriorStep G)
    (w v : Lp F 2 μ) (u : Phys × Phys → K)
    (read : ∀ᵐ x ∂μ, ⇑(G.kinetic (w x)) =ᵐ[μ] fun y => u (x,y))
    (raw : ∀ᵐ x ∂μ, ⇑(G.kinetic (v x)) =ᵐ[μ] fun y => u (x,y))
    (nest : ∀ i j, i < j → (s i).Nested (s j)) (rows : ∀ j, (s j).Row v)
    (words : HasFiniteConormalGraphs s v) :
    (∀ k, (s k).Row ((List.range k).foldl (fun f i => (s i).crop f) w)) ∧
      HasFiniteConormalGraphs s w := by
  have same := equal_of_kinetic_read G.kinetic (G.embed_inj.comp G.spec_inj) w v u read raw
  subst w
  exact ⟨fun k => physical_unused_row s nest v k (rows k), words⟩

/-- Supply the same native column used for the inner rows. A second
choice made by the common-core theorem is unique in the graph norm. -/
theorem PhysicalConormalGraphTower.on_native_root
    {E : Q →L[ℂ] K} {inj : Function.Injective E} {Y₀ : Set Phys} {mY : MeasurableSet Y₀}
    {J : ℕ → (supportedChart E inj mY).Mask} {u : Phys × Phys → K} {U : ℕ → Set Phys} {χ : ℕ → ℝ → ℝ}
    {Z ζ C : ℝ} {act : Phys → supported Q mY → supported Q mY → ℂ}
    (tower : PhysicalConormalGraphTower E inj mY J u U χ Z ζ C act)
    (w : GraphColumn E mY)
    (read : ∀ᵐ x ∂μ, lpValue (B:=K) (graphColumnValue E mY w x) =ᵐ[μ] fun y => u (x,y)) :
    let G := supportedChart E inj mY
    let V := ↥(graph (embed E mY))
    letI ip : InnerProductSpace ℂ V := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q:=↥(supported Q mY)) (K:=K) (embed E mY)
    ∃ s : ℕ → ConormalInteriorStep G,
      (∀ j, (s j).PhysicalReadout (J j) (U j) (χ j) Z ζ C act) ∧
      (∀ k, (s k).Row ((List.range k).foldl (fun f i => (s i).crop f) w)) ∧
      @HasFiniteConormalGraphs V (supported Q mY) (Lp K 2 μ) _ ip _ _ _ _ _ _ _ G s w := by
  let G := supportedChart E inj mY
  letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q mY)) (K := K) (embed E mY)
  obtain ⟨v, raw, s, data, nest, rows, words⟩ := tower
  exact ⟨s, data, native_rows_of_read G s w v u read raw nest rows words⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b r D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)

local notation "S" => Λ.supercell l hl
local notation "G" => (conormalTransverseChart Q (conormalAlpha_pos hD) mY)

private theorem keep_inner_of_core {a v w : ℝ} (core : a * v = v) (inner : v * w = w) :
    a * w = w := by
  calc
    a * w = a * (v * w) := congrArg (a * ·) inner.symm
    _ = w := by rw [← mul_assoc, core, inner]

/-- The fixed x and y plateaux leave the entire inner step unchanged.
Only the eightfold exterior plateau is required, uniformly in depth. -/
theorem physical_fixed_crop_nested (hw : 0 < width) (hb : 0 < b) (hr : 0 < r)
    (j : ℕ) (s t : ConormalInteriorStep G)
    (mask : s.J = conormalFixedGate Q hD mY hb j) (cutoff : s.χ = conormalFixedXCut r j)
    {g : Rep n} (d : FirstDerivatives S g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (keep : ∀ q, twoHoleSmoothRep n X Y (2*(2*(2*width))) q * g q = g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y, η y ≠ 0 → y ∈ closedBall (0:Phys) (b/4))
    (gate : t.J = conormalGate Q (conormalAlpha_pos hD) mY d sg η sm cp)
    (inside : t.U ⊆ closedBall (0:Phys) (r/8))
    (ref : ∀ x ∈ t.U, ∀ f h, t.F₀.val x f h = (2*D) • ∫ y in Y₀, referenceChartPair Q
      (((G).spectator f).val y) (((G).spectator h).val y) (x,y)) :
    s.Nested t := by
  have hY := conormalFixedYCut_spec hb j
  have flat (y : Phys) : conormalFixedYCut b j y * η y = η y := by
    by_cases he : η y = 0
    · rw [he, mul_zero]
    · rw [hY.2.2.2 y (off y he), one_mul]
  have scalar (x : Phys) (hx : x ∈ t.U) : s.χ ‖x‖ = 1 := by
    rw [cutoff]
    exact conormalFixedXCut_common hr j (inside hx)
  exact conormal_steps_nested Q (conormalAlpha_pos hD) mY
    (conormalFixedMaskFirst S n X Y width j) d (conormalFixedMask_perm n X Y width j) sg
    (fun q => keep_inner_of_core (conormalFixedMask_core n X Y hw j q) (keep q))
    (conormalFixedYCut b j) η hY.1 sm hY.2.1 cp flat s t mask gate scalar ref

end ThermalCrystals.Ground.GroundCell

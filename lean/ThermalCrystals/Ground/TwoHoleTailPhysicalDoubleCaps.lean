import ThermalCrystals.Ground.TwoHoleTailPhysicalSlotCharge
import ThermalCrystals.Ground.TwoHoleTailPhysicalRadialCaps
import ThermalCrystals.Ground.TwoHoleTailAssemblyYLayer

/-! Apply the two finite payments to the same P selected by
physical_double_pad. Its ordinary kernel is Gj on Ci. The other
five actions use the three displaced masks at h, k and h+k. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace (Lp K 2 μ)]

local notation "H" => Lp K 2 μ

/-- The two conclusions are the input to physical_finite_second_sections
with A₁ = physicalFirstCap E₁ Bd α m₀. The correction was selected for
all legal words. Only its bound uses the shorter length and slot ranges. -/
theorem physical_double_caps (G : AngularChartDomain F Q H 3)
    {Ncol j₀ m₀ N top K₂ : ℕ} (hcol : j₀ < Ncol) (hK₂ : m₀+2+j₀ ≤ K₂)
    (Cr : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (J₂ : Phys → ℕ → F →L[ℂ] F) (S : Phys → F →L[ℂ] F)
    (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (image : ∀ h f, G.kinetic (S h f) = cutShift _ mη h (G.kinetic f))
    {χ : ℕ → ℝ → ℝ} {t c₀ Rb : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (room : 2*N+4 ≤ top) (tr : t ≤ Rb)
    {ε δ E₀ E₁ h₀ Bd α : ℝ} (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ)
    (e₀ : 0 ≤ E₀) (e₁ : 0 ≤ E₁) (hBd : 0 ≤ Bd) (emb : ‖G.embed‖^2 ≤ α)
    (caps : PhysicalRadialCaps G J J₂ S η mη χ top h₀ Bd α)
    (root : PhysicalWiderRoot G J χ Cr.column j₀ m₀ N ε δ E₀)
    (h : Phys) (c : ℝ) (i : Fin 3) (s : ℝ) (nz : s ≠ 0)
    (hh : ‖h‖ < h₀/2) (hk : ‖s • EuclideanSpace.single i (1:ℝ)‖ < h₀/2)
    (R : F →L[ℂ] F) (U : ℕ → Set Phys) (sub : ∀ j ≤ 2*N+2, ball (0:Phys) t ⊆ U j)
    (Gi Gj Ghat : ∀ j, ConormalChartForm F (U j))
    (Bi Bj B₀ : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z : ℝ)
    {ζ ζmax Cy Cy₂ B Zmax κmax C₁ C₂ Dcut : ℝ} (hζ : 0 ≤ ζ) (hz : ζ ≤ ζmax)
    (hc : 0 ≤ Cy) (hc₂ : 0 ≤ Cy₂) (hb : 0 ≤ Dcut) :
    let k := s • EuclideanSpace.single i (1:ℝ)
    let Ci := Cr.quotient c (S h) (cutShift _ mη h) (image h)
    let Cj := Cr.quotient s⁻¹ (S k) (cutShift _ mη k) (image k)
    let Cij := Ci.quotient s⁻¹ (S k) (cutShift _ mη k) (image k)
    let A₁ := physicalFirstCap E₁ Bd α m₀
    let A := max (physicalFirstCap E₀ Bd α m₀) A₁
    PhysicalWiderRoot G J χ Ci.column j₀ m₀ (N+1) ε δ E₁ →
    PhysicalWiderRoot G J χ Cj.column j₀ m₀ (N+1) ε δ E₁ →
    ∀ (P : YPadData G Ci Cij K₂ (2*N+4) Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) 1 Rb B c₀),
    P.J = J → P.J₂ = J₂ k → P.χ = χ →
    ∀ corr : ℕ → List ConormalGenerator → (ProductChartGraph 3 F H →L⋆[ℂ] ℂ),
    (∀ j w l a d, P.Yd j w l a d = physicalTestYd (corr j w) (J j).full
      (angularTail l (Cij.column w)) (fun x => angularWeight a d x * χ j x)) →
    (∀ j ≤ 2*N+4, ∀ w : List ConormalGenerator, w.length < Ncol →
      PhysicalCorrectionRead Cr Ci Cj (Gi j) (Gj j) (Ghat j) Bi Bj
        (physicalMixedForm B₀ c s⁻¹ ζ (S k) R) Z w (corr j w)) →
    (∀ j ≤ 2*N+2,
      let Pj := (J j).full
      let W := (J (j+1)).value.comp G.kinetic
      (∀ l ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f v,
        ‖iteratedFDeriv ℝ l (fun y => (Gi j).val y f v) x‖ ≤ Cy * ‖f‖ * ‖v‖) ∧
      (∀ l ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f v,
        ‖iteratedFDeriv ℝ l (fun y => (Ghat j).val y f v) x‖ ≤ Cy₂ * ‖f‖ * ‖v‖) ∧
      (∀ x ∈ ball (0:Phys) t, ∀ f v, (Gi j).val x (Pj (Pj f)) v = (Gi j).val x (Pj f) (J₂ h j v)) ∧
      (∀ x ∈ ball (0:Phys) t, ∀ f v,
        (Ghat j).val x (Pj (Pj f)) v = (Ghat j).val x (Pj f) (J₂ (h+k) j v)) ∧
      DriftPayment H Bj Pj (J₂ k j) W ζmax 1 Dcut ∧ DriftPayment H Bi Pj (J₂ h j) W ζmax 1 Dcut) →
    (∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
      w.length ≤ j₀ → st.slot ≤ m₀+2 →
      ∃ V : Fin 3 → Lp F 2 μ, (∀ l, ‖V l‖^2 ≤ E₁) ∧ ∀ᵐ x ∂μ,
        let f := angularTail st.lemK (Cij.column w) x
        let v := angularTail st.lemK (Cr.column w) x
        let slotWeight := angularWeight (st.lemA ε) δ ‖x‖ * χ j ‖x‖
        let p := slotWeight^2 • (J j).full ((J j).full f)
        ‖(c*s⁻¹) • (B₀ p (S k v) - B₀ (R p) v)‖ ≤
          32 * ‖slotWeight • (J j).full f‖ * Real.sqrt (∑ l, ‖V l x‖^2)) →
    PhysicalFirstPayments G P.J P.J₂ P.χ Ci.column (G.kinetic.compLp (Cij.column []))
      j₀ m₀ N ε δ A₁ ∧
    ∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
      w.length ≤ j₀ → st.slot ≤ m₀+2 →
      P.Yd j w st.lemK (st.lemA ε) δ ≤ physicalDoubleCharge w st.lemK Rb Cy Cy₂ ζmax Dcut A := by
  intro k Ci Cj Cij A₁ A wide other P eJ eJ₂ eχ corr yd read actions mixed
  have hk' : ‖k‖ < h₀/2 := hk
  have total : ‖h+k‖ < h₀ := (norm_add_le h k).trans_lt (by linarith only [hh, hk'])
  have short : 2*N+2 ≤ top := by omega
  have pay : PhysicalFirstPayments G J (J₂ k) χ Ci.column (G.kinetic.compLp (Cij.column []))
      j₀ m₀ N ε δ A₁ :=
    caps.2.2 i s nz (by linarith only [hk, hh, norm_nonneg h]) (N := N) (by omega) hε he hδ e₁ Ci wide
  refine ⟨?_, ?_⟩
  · rw [eJ, eJ₂, eχ]
    exact pay
  intro j hj w st hw hs
  obtain ⟨jets, jets₂, move, move₂, pj, pi⟩ := actions j hj
  obtain ⟨V, bound, point⟩ := mixed j hj w st hw hs
  have shortOther : PhysicalWiderRoot G J χ Cj.column j₀ m₀ N ε δ E₁ :=
    fun l hl => other l (by omega)
  rw [yd]
  exact physical_double_slot_cap G hK₂ Cr Ci Cj Cij J (J₂ h) (J₂ k) (J₂ (h+k))
    cuts short tr hε he hδ e₀ e₁ hBd emb P.norming
    (fun l hl => caps.1 h (by linarith only [hh, norm_nonneg h]) l (hl.trans short))
    (fun l hl => caps.1 (h+k) total l (hl.trans short)) root shortOther pay j hj w st hw hs
    (sub j hj) (Gi j) (Gj j) (Ghat j) Bi Bj B₀ Z c s⁻¹ (S k) R hζ hz hc hc₂ hb (corr j w)
    (read j (by omega) w (hw.trans_lt hcol)) jets jets₂ V bound move move₂ pj pi point

end ThermalCrystals.Ground.ColumnEngine

import SciLean.Analysis.Calculus.HasTorsorFDeriv

namespace SciLean

section FwdTDeriv

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {Q : Type*} [AddTorsor W Q]

variable (𝕜) in
/-- `HasFwdTDerivAt 𝕜 f (x,dx) (y,dy)` states that the map `f : P → Q` between affine spaces
(torsors over the normed spaces `V` and `W`) has value `y = f x` and directional derivative
`dy = f' dx` at the point `x` in direction `dx`, where `f'` is the torsor derivative of `f`.

This is the forward-mode automatic differentiation relation: it bundles the value and the
directional derivative so that they can be computed together in a single pass. -/
structure HasFwdTDerivAt (f : P → Q) (xdx : P × V) (ydy : Q × W) : Prop where
  deriv :
    ∃ f', HasTorsorFDerivAt (𝕜:=𝕜) f f' xdx.1
         ∧
         f xdx.1 = ydy.1
         ∧
         f' xdx.2 = ydy.2

/-- Build `HasFwdTDerivAt` from a torsor derivative together with the value and directional
derivative equalities. -/
theorem hasFwdTDerivAt_intro {f : P → Q} {xdx : P × V} {ydy : Q × W} (f' : V →L[𝕜] W)
    (hf' : HasTorsorFDerivAt (𝕜:=𝕜) f f' xdx.1)
    (hv : f xdx.1 = ydy.1) (hd : f' xdx.2 = ydy.2) :
    HasFwdTDerivAt 𝕜 f xdx ydy := ⟨⟨f', hf', hv, hd⟩⟩

end FwdTDeriv

section Lemmas

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {Q : Type*} [AddTorsor W Q]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  {R : Type*} [AddTorsor U R]

/-- Identity. -/
theorem HasFwdTDerivAt.id (xdx : P × V) :
    HasFwdTDerivAt 𝕜 (fun x : P => x) xdx xdx := by
  refine hasFwdTDerivAt_intro (ContinuousLinearMap.id 𝕜 V) (hasTorsorFDerivAt_id xdx.1) rfl rfl

/-- Constant. -/
theorem HasFwdTDerivAt.const (xdx : P × V) (q : Q) :
    HasFwdTDerivAt 𝕜 (fun _ : P => q) xdx (q, 0) := by
  refine hasFwdTDerivAt_intro (0 : V →L[𝕜] W) (hasTorsorFDerivAt_const q xdx.1) rfl (by simp)

/-- Composition. -/
theorem HasFwdTDerivAt.comp
    {xdx : P × V}
    {g : P → Q} {ydy} (hg : HasFwdTDerivAt 𝕜 g xdx ydy)
    {f : Q → R} {zdz} (hf : HasFwdTDerivAt 𝕜 f ydy zdz) :
    HasFwdTDerivAt 𝕜 (fun x => f (g x)) xdx zdz := by
  obtain ⟨g', hg', hgv, hgd⟩ := hg.deriv
  obtain ⟨f', hf', hfv, hfd⟩ := hf.deriv
  rw [← hgv] at hf'
  refine hasFwdTDerivAt_intro (f'.comp g') (hf'.comp hg') ?_ ?_
  · rw [hgv, hfv]
  · simp only [ContinuousLinearMap.comp_apply]; rw [hgd, hfd]

/-- Evaluation (analogue of `apply_rule`). -/
theorem HasFwdTDerivAt.eval {I : Type*} [Fintype I] (i : I) (xdx : (I → P) × (I → V)) :
    HasFwdTDerivAt 𝕜 (fun x : I → P => x i) xdx
      (let (x, dx) := xdx
       (x i, dx i)) := by
  obtain ⟨x, dx⟩ := xdx
  exact hasFwdTDerivAt_intro _ (hasTorsorFDerivAt_eval i x) rfl rfl

/-- Pi rule. -/
theorem HasFwdTDerivAt.pi {I : Type*} [Fintype I] {f : P → I → Q} {xdx : P × V}
    {ydy : I → Q × W} (hf : ∀ i, HasFwdTDerivAt 𝕜 (fun x => f x i) xdx (ydy i)) :
    HasFwdTDerivAt 𝕜 (fun x => f x) xdx
      (fun i => (ydy i).1, fun i => (ydy i).2) := by
  choose f' hf' hfv hfd using fun i => (hf i).deriv
  refine hasFwdTDerivAt_intro (ContinuousLinearMap.pi f') (hasTorsorFDerivAt_pi f hf') ?_ ?_
  · funext i; exact hfv i
  · funext i; simpa using hfd i

/-- Pairing. -/
theorem HasFwdTDerivAt.prod
    {xdx : P × V}
    {f : P → Q} {ydy} (hf : HasFwdTDerivAt 𝕜 f xdx ydy)
    {g : P → R} {zdz} (hg : HasFwdTDerivAt 𝕜 g xdx zdz) :
    HasFwdTDerivAt 𝕜 (fun x => (f x, g x)) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       ((y, z), (dy, dz))) := by
  obtain ⟨f', hf', hfv, hfd⟩ := hf.deriv
  obtain ⟨g', hg', hgv, hgd⟩ := hg.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  refine hasFwdTDerivAt_intro (f'.prod g') (hf'.prod hg') ?_ ?_
  · simp_all
  · simp_all

/-- First projection. -/
theorem HasFwdTDerivAt.fst (xdx : (P × Q) × (V × W)) :
    HasFwdTDerivAt 𝕜 (Prod.fst : P × Q → P) xdx
      (let (x, dx) := xdx
       (x.1, dx.1)) := by
  obtain ⟨x, dx⟩ := xdx
  exact hasFwdTDerivAt_intro _ (hasTorsorFDerivAt_fst x) rfl rfl

/-- Second projection. -/
theorem HasFwdTDerivAt.snd (xdx : (P × Q) × (V × W)) :
    HasFwdTDerivAt 𝕜 (Prod.snd : P × Q → Q) xdx
      (let (x, dx) := xdx
       (x.2, dx.2)) := by
  obtain ⟨x, dx⟩ := xdx
  exact hasFwdTDerivAt_intro _ (hasTorsorFDerivAt_snd x) rfl rfl

/-- Torsor `+ᵥ`. -/
theorem HasFwdTDerivAt.vadd
    {xdx : P × V}
    {g : P → W} {ydy} (hg : HasFwdTDerivAt 𝕜 g xdx ydy)
    {h : P → Q} {zdz} (hh : HasFwdTDerivAt 𝕜 h xdx zdz) :
    HasFwdTDerivAt 𝕜 (fun x => g x +ᵥ h x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       (y +ᵥ z, dy + dz)) := by
  obtain ⟨g', hg', hgv, hgd⟩ := hg.deriv
  obtain ⟨h', hh', hhv, hhd⟩ := hh.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  refine hasFwdTDerivAt_intro (g' + h') (hg'.vadd hh') ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.add_apply] at *; simp_all

/-- Torsor `-ᵥ`. -/
theorem HasFwdTDerivAt.vsub
    {xdx : P × V}
    {g : P → Q} {ydy} (hg : HasFwdTDerivAt 𝕜 g xdx ydy)
    {h : P → Q} {zdz} (hh : HasFwdTDerivAt 𝕜 h xdx zdz) :
    HasFwdTDerivAt 𝕜 (fun x => g x -ᵥ h x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       (y -ᵥ z, dy - dz)) := by
  obtain ⟨g', hg', hgv, hgd⟩ := hg.deriv
  obtain ⟨h', hh', hhv, hhd⟩ := hh.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  refine hasFwdTDerivAt_intro (g' - h') (hg'.vsub hh') ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.sub_apply] at *; simp_all

/-- Sum. -/
theorem HasFwdTDerivAt.add
    {xdx : P × V}
    {c : P → W} {ydy} (hc : HasFwdTDerivAt 𝕜 c xdx ydy)
    {d : P → W} {zdz} (hd : HasFwdTDerivAt 𝕜 d xdx zdz) :
    HasFwdTDerivAt 𝕜 (fun x => c x + d x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       (y + z, dy + dz)) := by
  obtain ⟨c', hc', hcv, hcd⟩ := hc.deriv
  obtain ⟨d', hd', hdv, hdd⟩ := hd.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  refine hasFwdTDerivAt_intro (c' + d') (hc'.add hd') ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.add_apply] at *; simp_all

/-- Difference. -/
theorem HasFwdTDerivAt.sub
    {xdx : P × V}
    {c : P → W} {ydy} (hc : HasFwdTDerivAt 𝕜 c xdx ydy)
    {d : P → W} {zdz} (hd : HasFwdTDerivAt 𝕜 d xdx zdz) :
    HasFwdTDerivAt 𝕜 (fun x => c x - d x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       (y - z, dy - dz)) := by
  obtain ⟨c', hc', hcv, hcd⟩ := hc.deriv
  obtain ⟨d', hd', hdv, hdd⟩ := hd.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  refine hasFwdTDerivAt_intro (c' - d') (hc'.sub hd') ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.sub_apply] at *; simp_all

/-- Negation. -/
theorem HasFwdTDerivAt.neg
    {xdx : P × V}
    {c : P → W} {ydy} (hc : HasFwdTDerivAt 𝕜 c xdx ydy) :
    HasFwdTDerivAt 𝕜 (fun x => - c x) xdx
      (let (y, dy) := ydy
       (-y, -dy)) := by
  obtain ⟨c', hc', hcv, hcd⟩ := hc.deriv
  obtain ⟨y, dy⟩ := ydy
  refine hasFwdTDerivAt_intro (-c') hc'.neg ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.neg_apply] at *; simp_all

/-- Scalar multiplication. -/
theorem HasFwdTDerivAt.smul
    {xdx : P × V}
    {a : P → 𝕜} {ydy} (ha : HasFwdTDerivAt 𝕜 a xdx ydy)
    {b : P → W} {zdz} (hb : HasFwdTDerivAt 𝕜 b xdx zdz) :
    HasFwdTDerivAt 𝕜 (fun x => a x • b x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       let y := y; let z := z
       (y • z, y • dz + dy • z)) := by
  obtain ⟨a', ha', hav, had⟩ := ha.deriv
  obtain ⟨b', hb', hbv, hbd⟩ := hb.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  refine hasFwdTDerivAt_intro (a xdx.1 • b' + a'.smulRight (b xdx.1)) (ha'.smul hb') ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply] at *
    simp_all

/-- Finite sum. -/
theorem HasFwdTDerivAt.sum {ι : Type*} {s : Finset ι} {f : ι → P → W} {xdx : P × V}
    {ydy : ι → W × W} (hf : ∀ i ∈ s, HasFwdTDerivAt 𝕜 (f i) xdx (ydy i)) :
    HasFwdTDerivAt 𝕜 (fun x => ∑ i ∈ s, f i x) xdx
      (∑ i ∈ s, (ydy i).1, ∑ i ∈ s, (ydy i).2) := by
  replace hf := fun i hi => (hf i hi).deriv
  choose! f' hf' hfv hfd using hf
  refine hasFwdTDerivAt_intro (∑ i ∈ s, f' i) (HasTorsorFDerivAt.sum (fun i hi => hf' i hi)) ?_ ?_
  · simpa using Finset.sum_congr rfl (fun i hi => hfv i hi)
  · simp only [ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i hi => hfd i hi)

end Lemmas

section Algebra

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]
  {A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]

/-- Product over a normed commutative algebra. -/
theorem HasFwdTDerivAt.mul
    {xdx : P × V}
    {f : P → A} {ydy} (hf : HasFwdTDerivAt 𝕜 f xdx ydy)
    {g : P → A} {zdz} (hg : HasFwdTDerivAt 𝕜 g xdx zdz) :
    HasFwdTDerivAt 𝕜 (fun x => f x * g x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       let y := y; let z := z
       (y * z, y • dz + z • dy)) := by
  obtain ⟨f', hf', hfv, hfd⟩ := hf.deriv
  obtain ⟨g', hg', hgv, hgd⟩ := hg.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  refine hasFwdTDerivAt_intro (f xdx.1 • g' + g xdx.1 • f') (hf'.mul hg') ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply] at *
    simp_all

/-- Power with natural exponent over a normed commutative algebra. -/
theorem HasFwdTDerivAt.pow
    {xdx : P × V} (n : ℕ)
    {c : P → A} {ydy} (hc : HasFwdTDerivAt 𝕜 c xdx ydy) :
    HasFwdTDerivAt 𝕜 (fun x => c x ^ n) xdx
      (let (y, dy) := ydy
       let y := y
       (y ^ n, (n • y ^ (n - 1)) • dy)) := by
  obtain ⟨c', hc', hcv, hcd⟩ := hc.deriv
  obtain ⟨y, dy⟩ := ydy
  refine hasFwdTDerivAt_intro ((n • c xdx.1 ^ (n - 1)) • c') (hc'.pow n) ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.smul_apply] at *; simp_all

end Algebra

section Field

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]

open ContinuousLinearMap in
/-- Inverse over a field, away from zeros. -/
theorem HasFwdTDerivAt.inv
    {xdx : P × V}
    {c : P → 𝕜} {ydy} (hc : HasFwdTDerivAt 𝕜 c xdx ydy) (hy : ydy.1 ≠ 0) :
    HasFwdTDerivAt 𝕜 (fun x => (c x)⁻¹) xdx
      (let (y, dy) := ydy
       let y := y
       (y⁻¹, -(y ^ 2)⁻¹ * dy)) := by
  obtain ⟨c', hc', hcv, hcd⟩ := hc.deriv
  obtain ⟨y, dy⟩ := ydy
  simp only at hy hcv hcd
  have hcp : c xdx.1 ≠ 0 := by rw [hcv]; exact hy
  refine hasFwdTDerivAt_intro _ (hc'.inv hcp) ?_ ?_
  · simp_all
  · simp only [comp_apply, toSpanSingleton_apply, smul_eq_mul] at *
    rw [hcv, hcd]; ring

open ContinuousLinearMap in
/-- Quotient over a field, away from zeros of the denominator. -/
theorem HasFwdTDerivAt.div
    {xdx : P × V}
    {c : P → 𝕜} {ydy} (hc : HasFwdTDerivAt 𝕜 c xdx ydy)
    {d : P → 𝕜} {zdz} (hd : HasFwdTDerivAt 𝕜 d xdx zdz) (hz : zdz.1 ≠ 0) :
    HasFwdTDerivAt 𝕜 (fun x => c x / d x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       let y := y; let z := z
       (y / z, (dy * z - y * dz) / z ^ 2)) := by
  obtain ⟨c', hc', hcv, hcd⟩ := hc.deriv
  obtain ⟨d', hd', hdv, hdd⟩ := hd.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  simp only at hz hcv hcd hdv hdd
  have hdp : d xdx.1 ≠ 0 := by rw [hdv]; exact hz
  refine hasFwdTDerivAt_intro _ (hc'.div hd' hdp) ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      comp_apply, toSpanSingleton_apply, smul_eq_mul] at *
    rw [hcv, hcd, hdv, hdd]; field_simp; ring

open ContinuousLinearMap in
/-- Power with integer exponent over a field. -/
theorem HasFwdTDerivAt.zpow
    {xdx : P × V} (n : ℤ)
    {c : P → 𝕜} {ydy} (hc : HasFwdTDerivAt 𝕜 c xdx ydy) (hy : ydy.1 ≠ 0 ∨ 0 ≤ n) :
    HasFwdTDerivAt 𝕜 (fun x => c x ^ n) xdx
      (let (y, dy) := ydy
       let y := y
       (y ^ n, ((n : 𝕜) * y ^ (n - 1)) * dy)) := by
  obtain ⟨c', hc', hcv, hcd⟩ := hc.deriv
  obtain ⟨y, dy⟩ := ydy
  simp only at hy hcv hcd
  have hcp : c xdx.1 ≠ 0 ∨ 0 ≤ n := by rw [hcv]; exact hy
  refine hasFwdTDerivAt_intro _ (hc'.zpow n hcp) ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at *; rw [hcv, hcd]

end Field

section InnerProductSpace

open RealInnerProductSpace ContinuousLinearMap

variable
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Type*} [AddTorsor V P]
  {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Inner product (differentiated over `ℝ`). -/
theorem HasFwdTDerivAt.inner
    {xdx : P × V}
    {f : P → E} {ydy} (hf : HasFwdTDerivAt ℝ f xdx ydy)
    {g : P → E} {zdz} (hg : HasFwdTDerivAt ℝ g xdx zdz) :
    HasFwdTDerivAt ℝ (fun x => Inner.inner 𝕜 (f x) (g x)) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       let y := y; let z := z
       (Inner.inner 𝕜 y z, Inner.inner 𝕜 y dz + Inner.inner 𝕜 dy z)) := by
  obtain ⟨f', hf', hfv, hfd⟩ := hf.deriv
  obtain ⟨g', hg', hgv, hgd⟩ := hg.deriv
  obtain ⟨y, dy⟩ := ydy
  obtain ⟨z, dz⟩ := zdz
  refine hasFwdTDerivAt_intro _ (hf'.inner hg') ?_ ?_
  · simp_all
  · simp only [comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at *
    rw [hfv, hfd, hgv, hgd]

/-- Squared norm (differentiated over `ℝ`). -/
theorem HasFwdTDerivAt.norm_sq
    {xdx : P × V}
    {f : P → F} {ydy} (hf : HasFwdTDerivAt ℝ f xdx ydy) :
    HasFwdTDerivAt ℝ (fun x => ‖f x‖ ^ 2) xdx
      (let (y, dy) := ydy
       let y := y
       (‖y‖ ^ 2, 2 • Inner.inner ℝ y dy)) := by
  obtain ⟨f', hf', hfv, hfd⟩ := hf.deriv
  obtain ⟨y, dy⟩ := ydy
  refine hasFwdTDerivAt_intro _ hf'.norm_sq ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.smul_apply, comp_apply, innerSL_apply_apply] at *
    rw [hfv, hfd]

/-- Norm (differentiated over `ℝ`), away from zeros. -/
theorem HasFwdTDerivAt.norm
    {xdx : P × V}
    {f : P → F} {ydy} (hf : HasFwdTDerivAt ℝ f xdx ydy) (hy : ydy.1 ≠ 0) :
    HasFwdTDerivAt ℝ (fun x => ‖f x‖) xdx
      (let (y, dy) := ydy
       let y := y
       (‖y‖, ‖y‖⁻¹ • Inner.inner ℝ y dy)) := by
  obtain ⟨f', hf', hfv, hfd⟩ := hf.deriv
  obtain ⟨y, dy⟩ := ydy
  simp only at hy hfv hfd
  have h0 : f xdx.1 ≠ 0 := by rw [hfv]; exact hy
  refine hasFwdTDerivAt_intro _ (hf'.norm h0) ?_ ?_
  · simp_all
  · simp only [ContinuousLinearMap.smul_apply, comp_apply, innerSL_apply_apply] at *
    rw [hfv, hfd]

end InnerProductSpace

end SciLean

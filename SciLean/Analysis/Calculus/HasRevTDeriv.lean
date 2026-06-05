import SciLean.Analysis.Calculus.HasTorsorFDeriv
import SciLean.Analysis.AdjointSpace.Adjoint

namespace SciLean

set_option linter.unusedVariables false

section RevTDeriv

variable
  {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [AdjointSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]
  {W : Type*} [NormedAddCommGroup W] [AdjointSpace 𝕜 W]
  {Q : Type*} [AddTorsor W Q]

variable (𝕜) in
/-- `HasRevTDerivUpdateAt 𝕜 f x (y, df)` states that the map `f : P → Q` between affine spaces
(torsors over `V` and `W`) has value `y = f x` and reverse derivative `df` at `x`, where
`df dy dx = dx + (f')† dy` accumulates the adjoint of the torsor derivative `f'` applied to the
output cotangent `dy` into the input-cotangent accumulator `dx`.

This is the *update* (accumulating) form of reverse-mode automatic differentiation. -/
structure HasRevTDerivUpdateAt (f : P → Q) (x : P) (ydf : Q × (W → V → V)) : Prop where
  deriv :
    ∃ f', HasTorsorFDerivAt (𝕜:=𝕜) f f' x
         ∧
         f x = ydf.1
         ∧
         ∀ dx dy, dy + adjoint 𝕜 f' dx = ydf.2 dx dy

/-- Build `HasRevTDerivUpdateAt` from a torsor derivative together with the value equality and the
update/adjoint equality. -/
theorem hasRevTDerivUpdateAt_intro {f : P → Q} {x : P} {ydf : Q × (W → V → V)} (f' : V →L[𝕜] W)
    (hf' : HasTorsorFDerivAt (𝕜:=𝕜) f f' x)
    (hv : f x = ydf.1)
    (hd : ∀ dx dy, dy + adjoint 𝕜 f' dx = ydf.2 dx dy) :
    HasRevTDerivUpdateAt 𝕜 f x ydf := ⟨⟨f', hf', hv, hd⟩⟩

end RevTDeriv

section Lemmas

variable
  {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [AdjointSpace 𝕜 V] [CompleteSpace V]
  {P : Type*} [AddTorsor V P]
  {W : Type*} [NormedAddCommGroup W] [AdjointSpace 𝕜 W] [CompleteSpace W]
  {Q : Type*} [AddTorsor W Q]
  {U : Type*} [NormedAddCommGroup U] [AdjointSpace 𝕜 U] [CompleteSpace U]
  {R : Type*} [AddTorsor U R]

/-- Identity. -/
theorem HasRevTDerivAt.id (x : P) :
    HasRevTDerivUpdateAt 𝕜 (fun x : P => x) x
      (x, fun dx dx' => dx' + dx) := by
  refine hasRevTDerivUpdateAt_intro (ContinuousLinearMap.id 𝕜 V) (hasTorsorFDerivAt_id x) rfl ?_
  intro dx dy
  show dy + adjoint 𝕜 (fun x : V => x) dx = dy + dx
  fun_trans

/-- Constant. -/
theorem HasRevTDerivAt.const (x : P) (q : Q) :
    HasRevTDerivUpdateAt 𝕜 (fun _ : P => q) x
      (q, fun _ dx => dx) := by
  refine hasRevTDerivUpdateAt_intro (0 : V →L[𝕜] W) (hasTorsorFDerivAt_const q x) rfl ?_
  intro dx dy
  show dy + adjoint 𝕜 (fun _ : V => (0 : W)) dx = dy
  fun_trans

/-- Composition. -/
theorem HasRevTDerivAt.comp
    {x : P}
    {g : P → Q} {ydg} (hg : HasRevTDerivUpdateAt 𝕜 g x ydg)
    {f : Q → R} {zdf} (hf : HasRevTDerivUpdateAt 𝕜 f ydg.1 zdf) :
    HasRevTDerivUpdateAt 𝕜 (fun x => f (g x)) x
      (let (y, dg) := ydg
       let (z, df) := zdf
       (z, fun dx dz => dg (df dx 0) dz)) := by
  obtain ⟨g', hg', hgv, hgd⟩ := hg.deriv
  obtain ⟨f', hf', hfv, hfd⟩ := hf.deriv
  obtain ⟨y, dg⟩ := ydg
  obtain ⟨z, df⟩ := zdf
  simp only [] at hgv hfv hgd hfd hf'
  rw [← hgv] at hf'
  refine hasRevTDerivUpdateAt_intro (f'.comp g') (hf'.comp hg') ?_ ?_
  · show f (g x) = z; rw [hgv, hfv]
  · intro dx dy
    show dy + adjoint 𝕜 (f'.comp g') dx = dg (df dx 0) dy
    rw [← hgd, ← hfd]
    simp only [zero_add]
    show dy + adjoint 𝕜 (fun v => f' (g' v)) dx = dy + adjoint 𝕜 g' (adjoint 𝕜 f' dx)
    fun_trans

/-- Evaluation (analogue of `apply_rule`). -/
theorem HasRevTDerivAt.eval {I : Type*} {nI} [IndexType I nI] [Fold I] [DecidableEq I]
    (i : I) (x : I → P) :
    HasRevTDerivUpdateAt 𝕜 (fun x : I → P => x i) x
      (x i, fun dxi dx j => dx j + if i = j then dxi else 0) := sorry_proof

-- /-- Pi rule. -/
-- theorem HasRevTDerivAt.pi {I : Type*} {nI} [IndexType I nI] [Fold I] [DecidableEq I]
--     {f : P → I → Q} {x : P}
--     {ydf : I → Q × (W → V → V)}
--     (hf : ∀ i, HasRevTDerivUpdateAt 𝕜 (fun x => f x i) x (ydf i)) :
--     HasRevTDerivUpdateAt 𝕜 (fun x => f x) x
--       (fun i => (ydf i).1,
--        fun dy dx =>
--          let dy := dy
--          dx + ∑ᴵ i, (ydf i).2 (dy i) 0) := sorry_proof

/-- Pairing. -/
theorem HasRevTDerivAt.prod
    {x : P}
    {f : P → Q} {ydf} (hf : HasRevTDerivUpdateAt 𝕜 f x ydf)
    {g : P → R} {zdg} (hg : HasRevTDerivUpdateAt 𝕜 g x zdg) :
    HasRevTDerivUpdateAt 𝕜 (fun x => (f x, g x)) x
      (let (y, df) := ydf
       let (z, dg) := zdg
       ((y, z), fun dyz dx => let (dq, dr) := dyz; dg dr (df dq dx))) := sorry_proof

/-- First projection. -/
theorem HasRevTDerivAt.fst (x : P × Q) :
    HasRevTDerivUpdateAt 𝕜 (Prod.fst : P × Q → P) x
      (x.1, fun dv dxy => (dxy.1 + dv, dxy.2)) := sorry_proof

/-- Second projection. -/
theorem HasRevTDerivAt.snd (x : P × Q) :
    HasRevTDerivUpdateAt 𝕜 (Prod.snd : P × Q → Q) x
      (x.2, fun dw dxy => (dxy.1, dxy.2 + dw)) := sorry_proof

/-- Torsor `+ᵥ`. -/
theorem HasRevTDerivAt.vadd
    {x : P}
    {g : P → W} {ydg} (hg : HasRevTDerivUpdateAt 𝕜 g x ydg)
    {h : P → Q} {zdh} (hh : HasRevTDerivUpdateAt 𝕜 h x zdh) :
    HasRevTDerivUpdateAt 𝕜 (fun x => g x +ᵥ h x) x
      (let (y, dg) := ydg
       let (z, dh) := zdh
       (y +ᵥ z, fun dw dx => let dw := dw; dg dw (dh dw dx))) := sorry_proof

/-- Torsor `-ᵥ`. -/
theorem HasRevTDerivAt.vsub
    {x : P}
    {g : P → Q} {ydg} (hg : HasRevTDerivUpdateAt 𝕜 g x ydg)
    {h : P → Q} {zdh} (hh : HasRevTDerivUpdateAt 𝕜 h x zdh) :
    HasRevTDerivUpdateAt 𝕜 (fun x => g x -ᵥ h x) x
      (let (y, dg) := ydg
       let (z, dh) := zdh
       (y -ᵥ z, fun dw dx => let dw := dw; dg dw dx - dh dw 0)) := sorry_proof

/-- Sum. -/
theorem HasRevTDerivAt.add
    {x : P}
    {c : P → W} {ydc} (hc : HasRevTDerivUpdateAt 𝕜 c x ydc)
    {d : P → W} {zdd} (hd : HasRevTDerivUpdateAt 𝕜 d x zdd) :
    HasRevTDerivUpdateAt 𝕜 (fun x => c x + d x) x
      (let (y, dc) := ydc
       let (z, dd) := zdd
       (y + z, fun dw dx => let dw := dw; dc dw (dd dw dx))) := sorry_proof

/-- Difference. -/
theorem HasRevTDerivAt.sub
    {x : P}
    {c : P → W} {ydc} (hc : HasRevTDerivUpdateAt 𝕜 c x ydc)
    {d : P → W} {zdd} (hd : HasRevTDerivUpdateAt 𝕜 d x zdd) :
    HasRevTDerivUpdateAt 𝕜 (fun x => c x - d x) x
      (let (y, dc) := ydc
       let (z, dd) := zdd
       (y - z, fun dw dx => let dw := dw; dc dw dx - dd dw 0)) := sorry_proof

/-- Negation. -/
theorem HasRevTDerivAt.neg
    {x : P}
    {c : P → W} {ydc} (hc : HasRevTDerivUpdateAt 𝕜 c x ydc) :
    HasRevTDerivUpdateAt 𝕜 (fun x => - c x) x
      (let (y, dc) := ydc
       (-y, fun dw dx => dc (-dw) dx)) := sorry_proof

/-- Finite sum. -/
theorem HasRevTDerivAt.sum {ι : Type*} {s : Finset ι} {f : ι → P → W} {x : P}
    {ydf : ι → W × (W → V → V)}
    (hf : ∀ i ∈ s, HasRevTDerivUpdateAt 𝕜 (f i) x (ydf i)) :
    HasRevTDerivUpdateAt 𝕜 (fun x => ∑ i ∈ s, f i x) x
      (∑ i ∈ s, (ydf i).1,
       fun dw dx =>
         let dw := dw
         dx + ∑ i ∈ s, (ydf i).2 dw 0) := sorry_proof

/-- Scalar multiplication. -/
theorem HasRevTDerivAt.smul
    {x : P}
    {a : P → 𝕜} {yda} (ha : HasRevTDerivUpdateAt 𝕜 a x yda)
    {b : P → W} {zdb} (hb : HasRevTDerivUpdateAt 𝕜 b x zdb) :
    HasRevTDerivUpdateAt 𝕜 (fun x => a x • b x) x
      (let (y, da) := yda
       let (z, db) := zdb
       let y := y; let z := z
       (y • z, fun dw dx => let dw := dw; da (Inner.inner 𝕜 z dw) (db (y • dw) dx))) := sorry_proof

end Lemmas

section Field

variable
  {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [AdjointSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]

/-- Product (scalar valued). -/
theorem HasRevTDerivAt.mul
    {x : P}
    {g : P → 𝕜} {ydg} (hg : HasRevTDerivUpdateAt 𝕜 g x ydg)
    {f : P → 𝕜} {zdf} (hf : HasRevTDerivUpdateAt 𝕜 f x zdf) :
    HasRevTDerivUpdateAt 𝕜 (fun x => g x * f x) x
      (let (y, dg) := ydg
       let (z, df) := zdf
       let y := y; let z := z
       (y * z,
        fun dx dz =>
          let dx := dx
          dg (z * dx) (df (y * dx) dz))) := sorry_proof

/-- Power with natural exponent (scalar valued). -/
theorem HasRevTDerivAt.pow
    {x : P} (n : ℕ)
    {c : P → 𝕜} {ydc} (hc : HasRevTDerivUpdateAt 𝕜 c x ydc) :
    HasRevTDerivUpdateAt 𝕜 (fun x => c x ^ n) x
      (let (y, dc) := ydc
       let y := y
       (y ^ n, fun dr dx => dc ((n • y ^ (n - 1)) * dr) dx)) := sorry_proof

/-- Inverse (scalar valued), away from zeros. -/
theorem HasRevTDerivAt.inv
    {x : P}
    {c : P → 𝕜} {ydc} (hc : HasRevTDerivUpdateAt 𝕜 c x ydc) (hy : ydc.1 ≠ 0) :
    HasRevTDerivUpdateAt 𝕜 (fun x => (c x)⁻¹) x
      (let (y, dc) := ydc
       let y := y
       (y⁻¹, fun dr dx => dc (-(y ^ 2)⁻¹ * dr) dx)) := sorry_proof

/-- Quotient (scalar valued), away from zeros of the denominator. -/
theorem HasRevTDerivAt.div
    {x : P}
    {c : P → 𝕜} {ydc} (hc : HasRevTDerivUpdateAt 𝕜 c x ydc)
    {d : P → 𝕜} {zdd} (hd : HasRevTDerivUpdateAt 𝕜 d x zdd) (hz : zdd.1 ≠ 0) :
    HasRevTDerivUpdateAt 𝕜 (fun x => c x / d x) x
      (let (y, dc) := ydc
       let (z, dd) := zdd
       let y := y; let z := z
       (y / z,
        fun dr dx =>
          let dr := dr
          dc (z⁻¹ * dr) (dd (-(y / z ^ 2) * dr) dx))) := sorry_proof

/-- Power with integer exponent (scalar valued). -/
theorem HasRevTDerivAt.zpow
    {x : P} (n : ℤ)
    {c : P → 𝕜} {ydc} (hc : HasRevTDerivUpdateAt 𝕜 c x ydc) (hy : ydc.1 ≠ 0 ∨ 0 ≤ n) :
    HasRevTDerivUpdateAt 𝕜 (fun x => c x ^ n) x
      (let (y, dc) := ydc
       let y := y
       (y ^ n, fun dr dx => dc (((n : 𝕜) * y ^ (n - 1)) * dr) dx)) := sorry_proof

end Field

section InnerProductSpace

/-! ## Inner product and norm (reverse mode)

The cotangent propagation for the inner product carries complex conjugation when the scalar field
is complex; these statements use the no-conjugate convention (matching the `mul` rule above) and
should be revisited if a complex scalar field is needed. The norm rules are stated over `ℝ`. -/

variable
  {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [AdjointSpace 𝕜 V]
  {P : Type*} [AddTorsor V P]
  {W : Type*} [NormedAddCommGroup W] [AdjointSpace 𝕜 W]

/-- Inner product. -/
theorem HasRevTDerivAt.inner
    {x : P}
    {f : P → W} {ydf} (hf : HasRevTDerivUpdateAt 𝕜 f x ydf)
    {g : P → W} {zdg} (hg : HasRevTDerivUpdateAt 𝕜 g x zdg) :
    HasRevTDerivUpdateAt 𝕜 (fun x => Inner.inner 𝕜 (f x) (g x)) x
      (let (y, df) := ydf
       let (z, dg) := zdg
       let y := y; let z := z
       (Inner.inner 𝕜 y z, fun dr dx => let dr := dr; df (dr • z) (dg (dr • y) dx))) := sorry_proof

end InnerProductSpace

section RealInnerProductSpace

variable
  {V : Type*} [NormedAddCommGroup V] [AdjointSpace ℝ V]
  {P : Type*} [AddTorsor V P]
  {W : Type*} [NormedAddCommGroup W] [AdjointSpace ℝ W]

-- /-- Squared norm. -/
-- theorem HasRevTDerivAt.norm_sq
--     {x : P}
--     {f : P → W} {ydf} (hf : HasRevTDerivUpdateAt ℝ f x ydf) :
--     HasRevTDerivUpdateAt ℝ (fun x => ‖f x‖ ^ 2) x
--       (let (y, df) := ydf
--        let y := y
--        (‖y‖ ^ 2, fun dr dx => df ((2 * dr) • y) dx)) := sorry_proof

/-- Norm, away from zeros. -/
theorem HasRevTDerivAt.norm
    {x : P}
    {f : P → W} {ydf} (hf : HasRevTDerivUpdateAt ℝ f x ydf) (hy : ydf.1 ≠ 0) :
    HasRevTDerivUpdateAt ℝ (fun x => ‖f x‖) x
      (let (y, df) := ydf
       let y := y
       (‖y‖, fun dr dx => df ((‖y‖⁻¹ * dr) • y) dx)) := sorry_proof

end RealInnerProductSpace

end SciLean

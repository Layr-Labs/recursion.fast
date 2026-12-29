import LvmE2QField
import LvmFieldE2Correct
set_option autoImplicit false
namespace Lvm.FE2
theorem fk_two:(2:FK)=0:=by
  have:(2:FK)=1 + 1:=by norm_num
  rw [this]; rfl
theorem mul_def (a b:FE2) :
    a * b=⟨a.re * b.re + a.im * b.im,a.re * b.im + a.im * b.re + FK.x * (a.im * b.im)⟩:=by
  have h:(a.re + a.im) * (b.re + b.im) + a.re * b.re + a.im * b.im + FK.x * (a.im * b.im) =
      a.re * b.im + a.im * b.re + FK.x * (a.im * b.im):=by
    linear_combination (a.re * b.re + a.im * b.im) * fk_two
  show (⟨a.re * b.re + a.im * b.im,
    (a.re + a.im) * (b.re + b.im) + a.re * b.re + a.im * b.im + FK.x * (a.im * b.im)⟩:FE2)=_
  rw [h]
end Lvm.FE2

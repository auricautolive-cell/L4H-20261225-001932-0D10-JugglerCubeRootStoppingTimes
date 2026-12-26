import Juggler.Descent

namespace Juggler.Block454

private theorem checked1 : oddBlock 11 3719169 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3721217 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3723265 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3725313 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3719169 ≤ i) (hi : i < 3727361) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3723265
  ·
    by_cases cut1_2 : i < 3721217
    ·
      exact oddBlockSound 11 3719169 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3721217 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3725313
    ·
      exact oddBlockSound 11 3723265 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3725313 checked4 i (by omega) (by omega)

end Juggler.Block454

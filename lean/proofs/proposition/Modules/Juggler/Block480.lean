import Juggler.Descent

namespace Juggler.Block480

private theorem checked1 : oddBlock 11 3932161 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3934209 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3936257 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3938305 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3932161 ≤ i) (hi : i < 3940353) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3936257
  ·
    by_cases cut1_2 : i < 3934209
    ·
      exact oddBlockSound 11 3932161 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3934209 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3938305
    ·
      exact oddBlockSound 11 3936257 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3938305 checked4 i (by omega) (by omega)

end Juggler.Block480

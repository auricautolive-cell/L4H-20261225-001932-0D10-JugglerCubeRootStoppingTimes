import Juggler.Descent

namespace Juggler.Block105

private theorem checked1 : oddBlock 11 860161 = true := by decide +kernel
private theorem checked2 : oddBlock 11 862209 = true := by decide +kernel
private theorem checked3 : oddBlock 11 864257 = true := by decide +kernel
private theorem checked4 : oddBlock 11 866305 = true := by decide +kernel

theorem covered (i : Nat) (lo : 860161 ≤ i) (hi : i < 868353) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 864257
  ·
    by_cases cut1_2 : i < 862209
    ·
      exact oddBlockSound 11 860161 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 862209 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 866305
    ·
      exact oddBlockSound 11 864257 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 866305 checked4 i (by omega) (by omega)

end Juggler.Block105

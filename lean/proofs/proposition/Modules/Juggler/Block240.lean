import Juggler.Descent

namespace Juggler.Block240

private theorem checked1 : oddBlock 11 1966081 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1968129 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1970177 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1972225 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1966081 ≤ i) (hi : i < 1974273) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1970177
  ·
    by_cases cut1_2 : i < 1968129
    ·
      exact oddBlockSound 11 1966081 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1968129 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1972225
    ·
      exact oddBlockSound 11 1970177 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1972225 checked4 i (by omega) (by omega)

end Juggler.Block240

import Juggler.Descent

namespace Juggler.Block230

private theorem checked1 : oddBlock 11 1884161 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1886209 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1888257 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1890305 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1884161 ≤ i) (hi : i < 1892353) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1888257
  ·
    by_cases cut1_2 : i < 1886209
    ·
      exact oddBlockSound 11 1884161 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1886209 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1890305
    ·
      exact oddBlockSound 11 1888257 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1890305 checked4 i (by omega) (by omega)

end Juggler.Block230

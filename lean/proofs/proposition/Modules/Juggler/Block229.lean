import Juggler.Descent

namespace Juggler.Block229

private theorem checked1 : oddBlock 11 1875969 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1878017 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1880065 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1882113 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1875969 ≤ i) (hi : i < 1884161) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1880065
  ·
    by_cases cut1_2 : i < 1878017
    ·
      exact oddBlockSound 11 1875969 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1878017 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1882113
    ·
      exact oddBlockSound 11 1880065 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1882113 checked4 i (by omega) (by omega)

end Juggler.Block229

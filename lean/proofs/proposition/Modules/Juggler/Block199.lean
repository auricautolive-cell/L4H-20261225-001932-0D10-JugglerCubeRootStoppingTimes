import Juggler.Descent

namespace Juggler.Block199

private theorem checked1 : oddBlock 11 1630209 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1632257 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1634305 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1636353 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1630209 ≤ i) (hi : i < 1638401) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1634305
  ·
    by_cases cut1_2 : i < 1632257
    ·
      exact oddBlockSound 11 1630209 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1632257 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1636353
    ·
      exact oddBlockSound 11 1634305 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1636353 checked4 i (by omega) (by omega)

end Juggler.Block199

import Juggler.Descent

namespace Juggler.Block152

private theorem checked1 : oddBlock 11 1245185 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1247233 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1249281 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1251329 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1245185 ≤ i) (hi : i < 1253377) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1249281
  ·
    by_cases cut1_2 : i < 1247233
    ·
      exact oddBlockSound 11 1245185 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1247233 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1251329
    ·
      exact oddBlockSound 11 1249281 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1251329 checked4 i (by omega) (by omega)

end Juggler.Block152

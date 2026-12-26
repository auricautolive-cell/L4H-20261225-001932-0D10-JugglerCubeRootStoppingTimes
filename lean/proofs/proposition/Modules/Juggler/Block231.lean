import Juggler.Descent

namespace Juggler.Block231

private theorem checked1 : oddBlock 11 1892353 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1894401 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1896449 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1898497 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1892353 ≤ i) (hi : i < 1900545) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1896449
  ·
    by_cases cut1_2 : i < 1894401
    ·
      exact oddBlockSound 11 1892353 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1894401 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1898497
    ·
      exact oddBlockSound 11 1896449 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1898497 checked4 i (by omega) (by omega)

end Juggler.Block231

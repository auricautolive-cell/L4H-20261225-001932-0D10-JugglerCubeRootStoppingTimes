import Juggler.Descent

namespace Juggler.Block195

private theorem checked1 : oddBlock 11 1597441 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1599489 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1601537 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1603585 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1597441 ≤ i) (hi : i < 1605633) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1601537
  ·
    by_cases cut1_2 : i < 1599489
    ·
      exact oddBlockSound 11 1597441 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1599489 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1603585
    ·
      exact oddBlockSound 11 1601537 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1603585 checked4 i (by omega) (by omega)

end Juggler.Block195

import Juggler.Descent

namespace Juggler.Block228

private theorem checked1 : oddBlock 11 1867777 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1869825 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1871873 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1873921 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1867777 ≤ i) (hi : i < 1875969) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1871873
  ·
    by_cases cut1_2 : i < 1869825
    ·
      exact oddBlockSound 11 1867777 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1869825 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1873921
    ·
      exact oddBlockSound 11 1871873 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1873921 checked4 i (by omega) (by omega)

end Juggler.Block228

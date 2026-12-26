import Juggler.Descent

namespace Juggler.Block259

private theorem checked1 : oddBlock 11 2121729 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2123777 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2125825 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2127873 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2121729 ≤ i) (hi : i < 2129921) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2125825
  ·
    by_cases cut1_2 : i < 2123777
    ·
      exact oddBlockSound 11 2121729 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2123777 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2127873
    ·
      exact oddBlockSound 11 2125825 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2127873 checked4 i (by omega) (by omega)

end Juggler.Block259

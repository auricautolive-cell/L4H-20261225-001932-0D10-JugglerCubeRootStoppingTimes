import Juggler.Descent

namespace Juggler.Block213

private theorem checked1 : oddBlock 11 1744897 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1746945 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1748993 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1751041 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1744897 ≤ i) (hi : i < 1753089) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1748993
  ·
    by_cases cut1_2 : i < 1746945
    ·
      exact oddBlockSound 11 1744897 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1746945 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1751041
    ·
      exact oddBlockSound 11 1748993 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1751041 checked4 i (by omega) (by omega)

end Juggler.Block213

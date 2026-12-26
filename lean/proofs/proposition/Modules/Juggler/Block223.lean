import Juggler.Descent

namespace Juggler.Block223

private theorem checked1 : oddBlock 11 1826817 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1828865 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1830913 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1832961 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1826817 ≤ i) (hi : i < 1835009) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1830913
  ·
    by_cases cut1_2 : i < 1828865
    ·
      exact oddBlockSound 11 1826817 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1828865 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1832961
    ·
      exact oddBlockSound 11 1830913 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1832961 checked4 i (by omega) (by omega)

end Juggler.Block223

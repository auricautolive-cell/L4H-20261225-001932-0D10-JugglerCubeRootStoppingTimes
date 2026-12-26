import Juggler.Descent

namespace Juggler.Block224

private theorem checked1 : oddBlock 11 1835009 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1837057 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1839105 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1841153 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1835009 ≤ i) (hi : i < 1843201) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1839105
  ·
    by_cases cut1_2 : i < 1837057
    ·
      exact oddBlockSound 11 1835009 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1837057 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1841153
    ·
      exact oddBlockSound 11 1839105 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1841153 checked4 i (by omega) (by omega)

end Juggler.Block224

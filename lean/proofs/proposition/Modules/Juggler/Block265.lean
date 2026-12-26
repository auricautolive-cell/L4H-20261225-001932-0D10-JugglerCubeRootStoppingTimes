import Juggler.Descent

namespace Juggler.Block265

private theorem checked1 : oddBlock 11 2170881 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2172929 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2174977 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2177025 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2170881 ≤ i) (hi : i < 2179073) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2174977
  ·
    by_cases cut1_2 : i < 2172929
    ·
      exact oddBlockSound 11 2170881 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2172929 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2177025
    ·
      exact oddBlockSound 11 2174977 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2177025 checked4 i (by omega) (by omega)

end Juggler.Block265

const INTERNAL_SUFFIX = /(?<=[A-Za-z0-9_-])\$\d+(?![A-Za-z0-9_$])/g;

export function internalScopeName(surface: string, n: number): string {
  return `${surface}$${n}`;
}

export function isInternalScopeName(name: string): boolean {
  INTERNAL_SUFFIX.lastIndex = 0;
  return !name.startsWith('$') && INTERNAL_SUFFIX.test(name);
}

export function surfaceScopeName(name: string): string {
  if (name.startsWith('$')) return name;
  return name.replace(INTERNAL_SUFFIX, '');
}

export function surfaceScopeNamesInText(text: string): string {
  return text.replace(INTERNAL_SUFFIX, '');
}
